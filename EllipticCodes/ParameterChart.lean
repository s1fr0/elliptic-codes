module

public import EllipticCodes.ScalarChart

/-! Cleared implicit reconstruction with one independent base-field
parameter. The symbolic derivation holds the parameter constant, so total
degree bounds include both the challenge and the ordinary jet variables. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial
variable {F K : Type*} [Field F] [CommRing K] [IsDomain K] [Algebra F K]

noncomputable def paramShift (r : ℕ) : Option (Fin (r+1)) → MvPolynomial (Option (Fin (r+1))) K :=
  Option.elim' 0 (fun i => rename some (jetShift r i))

noncomputable def paramOperator (D : Derivation F K K) {r : ℕ}
    (T P : MvPolynomial (Option (Fin (r+1))) K) :=
  pderiv (some (Fin.last r)) T * jetOperator D (paramShift r) P -
    jetOperator D (paramShift r) T * pderiv (some (Fin.last r)) P

noncomputable def paramWord (D : Derivation F K K) (z : F) (f : K) (r : ℕ) : Option (Fin (r+1)) → K :=
  Option.elim' (algebraMap F K z) (derivativeWord D f r)

omit [IsDomain K] in
theorem param_chain (D : Derivation F K K) (z : F) (f : K) {r : ℕ}
    (T : MvPolynomial (Option (Fin (r+1))) K) (solution : eval (paramWord D z f r) T = 0)
    (P : MvPolynomial (Option (Fin (r+1))) K) :
    eval (paramWord D z f r) (paramOperator D T P) =
      eval (paramWord D z f r) (pderiv (some (Fin.last r)) T) * D (eval (paramWord D z f r) P) := by
  apply implicit_chain_rule D (paramShift r) _ (some (Fin.last r)) (D^[r+1] f) _ T solution
  intro i
  cases i with
  | none => simp [paramWord,paramShift]
  | some j =>
    by_cases h : j.val < r
    · have hz : Fin.last r ≠ j := by intro he; have eq := congrArg Fin.val he; simp at eq; omega
      simp [paramWord,paramShift,jetShift,h,hz,derivativeWord,Function.iterate_succ_apply']
    · have hj : Fin.last r = j := Fin.ext (by simp; omega)
      simp [paramWord,paramShift,jetShift,hj,derivativeWord,Function.iterate_succ_apply',
        show j.val = r by omega]

noncomputable def paramNumerator (D : Derivation F K K) {r : ℕ}
    (T : MvPolynomial (Option (Fin (r+1))) K) (k j : ℕ) : MvPolynomial (Option (Fin (r+1))) K :=
  let S := pderiv (some (Fin.last r)) T
  if h : j ≤ r then S^(2*k)*X (some ⟨j, by omega⟩)
  else S^(2*(k-(j-r)))*jetNumerator (paramOperator D T) S (X (some (Fin.last r))) (j-r)


omit [IsDomain K] in
theorem param_reconstructed_derivative (D : Derivation F K K) (z : F) (f : K) {r k j : ℕ}
    (T : MvPolynomial (Option (Fin (r+1))) K) (solution : eval (paramWord D z f r) T = 0) (hj : j ≤ k) :
    eval (paramWord D z f r) (paramNumerator D T k j) =
      (eval (paramWord D z f r) (pderiv (some (Fin.last r)) T))^(2*k) * D^[j] f := by
  let u := paramWord D z f r
  let S := pderiv (some (Fin.last r)) T
  by_cases h : j ≤ r
  · simp [paramNumerator, h, paramWord, derivativeWord]
  · have recurrence := eval_jetNumerator (eval u) D (paramOperator D T) S (X (some (Fin.last r)))
        (param_chain D z f T solution) (j-r)
    simp only [eval_X] at recurrence
    change eval u (paramNumerator D T k j) = (eval u S)^(2*k) * D^[j] f
    simp only [paramNumerator, dite_eq_right h, map_mul, map_pow]
    rw [recurrence, ← mul_assoc, ← pow_add]
    have last : u (some (Fin.last r)) = D^[r] f := rfl
    rw [last, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : r ≤ j)]
    congr 2
    omega


omit [IsDomain K] in
private theorem partial_degree_le {σ : Type*} (i : σ) (P : MvPolynomial σ K) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  by_cases h : pderiv i P = 0
  · simp [h]
  exact (partial_degree_drop P i h).le


private theorem shift_degree (r : ℕ) (i : Option (Fin (r+1))) :
    (paramShift r i : MvPolynomial _ K).totalDegree ≤ 1 := by
  cases i with
  | none => simp [paramShift]
  | some j =>
    apply (totalDegree_rename_le some (jetShift r j)).trans
    unfold jetShift
    split <;> simp

theorem paramOperator_degree (D : Derivation F K K) {r B : ℕ} (T P : MvPolynomial (Option (Fin (r+1))) K)
    (budget : T.totalDegree ≤ B) : (paramOperator D T P).totalDegree ≤ P.totalDegree+B := by
  apply (MvPolynomial.totalDegree_sub ..).trans (max_le _ _)
  · have h := totalDegree_mul (pderiv (some (Fin.last r)) T) (jetOperator D (paramShift r) P)
    have := (partial_degree_le (some (Fin.last r)) T).trans budget
    have := jetOperator_degree D _ (shift_degree r) P
    omega
  · have h := totalDegree_mul (jetOperator D (paramShift r) T) (pderiv (some (Fin.last r)) P)
    have := (jetOperator_degree D _ (shift_degree r) T).trans budget
    have := partial_degree_le (some (Fin.last r)) P
    omega

private theorem param_numerator_degree (D : Derivation F K K) {r B : ℕ} (T : MvPolynomial (Option (Fin (r+1))) K)
    (budget : T.totalDegree ≤ B) (t : ℕ) :
    (jetNumerator (paramOperator D T) (pderiv (some (Fin.last r)) T) (X (some (Fin.last r))) t).totalDegree ≤
      1+2*t*B := by
  let S := pderiv (some (Fin.last r)) T
  let V := paramOperator D T
  have hb : S.totalDegree ≤ B := (partial_degree_le _ _).trans budget
  have hvs : (V S).totalDegree ≤ B+B := (paramOperator_degree D T S budget).trans (by omega)
  induction t with
  | zero => simp [jetNumerator]
  | succ t ih =>
    let P := jetNumerator V S (X (some (Fin.last r))) t
    have hp : P.totalDegree ≤ 1+2*t*B := ih
    have hvp : (V P).totalDegree ≤ P.totalDegree+B := paramOperator_degree D T P budget
    change (S*V P - ((2*t : ℕ) : MvPolynomial _ K)*P*V S).totalDegree ≤ _
    apply (MvPolynomial.totalDegree_sub ..).trans (max_le _ _)
    · exact (totalDegree_mul ..).trans (by nlinarith only [hb, hp, hvp])
    · have hc : (((2*t : ℕ) : MvPolynomial (Option (Fin (r+1))) K)*P).totalDegree ≤ P.totalDegree := by
        rw [← nsmul_eq_mul]
        exact totalDegree_smul_le _ _
      exact (totalDegree_mul ..).trans (by nlinarith only [hc, hp, hvs])

theorem param_cleared_degree (D : Derivation F K K) {r B k j : ℕ} (T : MvPolynomial (Option (Fin (r+1))) K)
    (budget : T.totalDegree ≤ B) (hj : j ≤ k) :
    (paramNumerator D T k j).totalDegree ≤ 1+2*k*B := by
  let S := pderiv (some (Fin.last r)) T
  have hb : S.totalDegree ≤ B := (partial_degree_le _ _).trans budget
  have power (t : ℕ) : (S^(2*t)).totalDegree ≤ 2*t*B :=
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hb)
  unfold paramNumerator
  split
  · apply (totalDegree_mul ..).trans
    simp only [totalDegree_X]
    linarith only [power k]
  · apply (totalDegree_mul ..).trans
    have est := Nat.add_le_add (power (k-(j-r))) (param_numerator_degree D T budget (j-r))
    apply est.trans
    have eq := Nat.sub_add_cancel (by omega : j-r ≤ k)
    nlinarith only [congrArg (fun x => 2*x*B) eq]


end EllipticCodes
