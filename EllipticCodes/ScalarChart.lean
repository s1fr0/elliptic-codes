module

public import EllipticCodes.ChainRule
public import EllipticCodes.Separant

/-! Polynomial reconstruction of ordinary derivatives on a regular stage
over the curve function field. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial
variable {F K : Type*} [Field F] [CommRing K] [IsDomain K] [Algebra F K]

noncomputable def jetShift (r : ℕ) (i : Fin (r+1)) : MvPolynomial (Fin (r+1)) K :=
  if h : i.val < r then X ⟨i.val+1, by omega⟩ else 0

noncomputable def stageOperator (D : Derivation F K K) {r : ℕ} (T a : MvPolynomial (Fin (r+1)) K) :=
  pderiv (Fin.last r) T * jetOperator D (jetShift r) a -
    jetOperator D (jetShift r) T * pderiv (Fin.last r) a

noncomputable def derivativeWord (D : Derivation F K K) (f : K) (r : ℕ) (i : Fin (r+1)) : K :=
  D^[i.val] f

omit [IsDomain K] in
theorem stage_chain (D : Derivation F K K) (f : K) {r : ℕ} (T : MvPolynomial (Fin (r+1)) K)
    (solution : eval (derivativeWord D f r) T = 0) (a : MvPolynomial (Fin (r+1)) K) :
    eval (derivativeWord D f r) (stageOperator D T a) =
      eval (derivativeWord D f r) (pderiv (Fin.last r) T) * D (eval (derivativeWord D f r) a) := by
  apply implicit_chain_rule D (jetShift r) _ (Fin.last r) (D^[r+1] f) _ T solution
  intro i
  by_cases h : i.val < r
  · have diff : Fin.last r ≠ i := by intro he; have eq := congrArg Fin.val he; simp at eq; omega
    simp [jetShift, h, diff, derivativeWord, Function.iterate_succ_apply']
  · have eq : Fin.last r = i := Fin.ext (by simp; omega)
    simp [jetShift, eq, derivativeWord, Function.iterate_succ_apply', show i.val = r by omega]

noncomputable def jetPolynomialNumerator (D : Derivation F K K) {r : ℕ}
    (T : MvPolynomial (Fin (r+1)) K) (k j : ℕ) : MvPolynomial (Fin (r+1)) K :=
  let S := pderiv (Fin.last r) T
  if h : j ≤ r then S^(2*k)*X ⟨j, by omega⟩
  else S^(2*(k-(j-r)))*jetNumerator (stageOperator D T) S (X (Fin.last r)) (j-r)

omit [IsDomain K] in
theorem reconstructed_derivative (D : Derivation F K K) (f : K) {r k j : ℕ}
    (T : MvPolynomial (Fin (r+1)) K) (solution : eval (derivativeWord D f r) T = 0) (hj : j ≤ k) :
    eval (derivativeWord D f r) (jetPolynomialNumerator D T k j) =
      (eval (derivativeWord D f r) (pderiv (Fin.last r) T))^(2*k) * D^[j] f := by
  let u := derivativeWord D f r
  let S := pderiv (Fin.last r) T
  by_cases h : j ≤ r
  · simp [jetPolynomialNumerator, h, derivativeWord]
  · have recurrence := eval_jetNumerator (eval u) D (stageOperator D T) S (X (Fin.last r))
        (stage_chain D f T solution) (j-r)
    simp only [eval_X] at recurrence
    change eval u (jetPolynomialNumerator D T k j) = (eval u S)^(2*k) * D^[j] f
    simp only [jetPolynomialNumerator, dite_eq_right h, map_mul, map_pow]
    rw [recurrence, ← mul_assoc, ← pow_add]
    have last : u (Fin.last r) = D^[r] f := rfl
    rw [last, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : r ≤ j)]
    congr 2
    omega

omit [IsDomain K] in
private theorem partial_degree_le {σ : Type*} (i : σ) (P : MvPolynomial σ K) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  by_cases h : pderiv i P = 0
  · simp [h]
  exact (partial_degree_drop P i h).le

private theorem shift_degree (r : ℕ) (i : Fin (r+1)) :
    (jetShift r i : MvPolynomial _ K).totalDegree ≤ 1 := by
  unfold jetShift
  split <;> simp

theorem stageOperator_degree (D : Derivation F K K) {r B : ℕ} (T P : MvPolynomial (Fin (r+1)) K)
    (budget : T.totalDegree ≤ B) : (stageOperator D T P).totalDegree ≤ P.totalDegree+B := by
  apply (MvPolynomial.totalDegree_sub ..).trans (max_le _ _)
  · have h := totalDegree_mul (pderiv (Fin.last r) T) (jetOperator D (jetShift r) P)
    have := (partial_degree_le (Fin.last r) T).trans budget
    have := jetOperator_degree D _ (shift_degree r) P
    omega
  · have h := totalDegree_mul (jetOperator D (jetShift r) T) (pderiv (Fin.last r) P)
    have := (jetOperator_degree D _ (shift_degree r) T).trans budget
    have := partial_degree_le (Fin.last r) P
    omega

private theorem numerator_degree (D : Derivation F K K) {r B : ℕ} (T : MvPolynomial (Fin (r+1)) K)
    (budget : T.totalDegree ≤ B) (t : ℕ) :
    (jetNumerator (stageOperator D T) (pderiv (Fin.last r) T) (X (Fin.last r)) t).totalDegree ≤
      1+2*t*B := by
  let S := pderiv (Fin.last r) T
  let V := stageOperator D T
  have hb : S.totalDegree ≤ B := (partial_degree_le _ _).trans budget
  have hvs : (V S).totalDegree ≤ B+B := (stageOperator_degree D T S budget).trans (by omega)
  induction t with
  | zero => simp [jetNumerator]
  | succ t ih =>
    let P := jetNumerator V S (X (Fin.last r)) t
    have hp : P.totalDegree ≤ 1+2*t*B := ih
    have hvp : (V P).totalDegree ≤ P.totalDegree+B := stageOperator_degree D T P budget
    change (S*V P - ((2*t : ℕ) : MvPolynomial _ K)*P*V S).totalDegree ≤ _
    apply (MvPolynomial.totalDegree_sub ..).trans (max_le _ _)
    · exact (totalDegree_mul ..).trans (by nlinarith only [hb, hp, hvp])
    · have hc : (((2*t : ℕ) : MvPolynomial (Fin (r+1)) K)*P).totalDegree ≤ P.totalDegree := by
        rw [← nsmul_eq_mul]
        exact totalDegree_smul_le _ _
      exact (totalDegree_mul ..).trans (by nlinarith only [hc, hp, hvs])

theorem cleared_degree (D : Derivation F K K) {r B k j : ℕ} (T : MvPolynomial (Fin (r+1)) K)
    (budget : T.totalDegree ≤ B) (hj : j ≤ k) :
    (jetPolynomialNumerator D T k j).totalDegree ≤ 1+2*k*B := by
  let S := pderiv (Fin.last r) T
  have hb : S.totalDegree ≤ B := (partial_degree_le _ _).trans budget
  have power (t : ℕ) : (S^(2*t)).totalDegree ≤ 2*t*B :=
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hb)
  unfold jetPolynomialNumerator
  split
  · apply (totalDegree_mul ..).trans
    simp only [totalDegree_X]
    linarith only [power k]
  · apply (totalDegree_mul ..).trans
    have est := Nat.add_le_add (power (k-(j-r))) (numerator_degree D T budget (j-r))
    apply est.trans
    have eq := Nat.sub_add_cancel (by omega : j-r ≤ k)
    nlinarith only [congrArg (fun x => 2*x*B) eq]

end EllipticCodes
