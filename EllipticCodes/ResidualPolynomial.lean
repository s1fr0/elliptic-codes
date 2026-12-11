module

public import EllipticCodes.ScalarChart
public import EllipticCodes.GlobalJetMatrix

/-! Degree and exact support of each coordinate residual over the generic
center. Matrix entries are functions on the curve, so no choice of a
rational expansion point is needed for an individual candidate. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial Matrix
open scoped Matrix

variable {F R N I : Type*} [Field F] [CommRing R] [IsDomain R] [Algebra F R]
  [Fintype N] [DecidableEq N]

noncomputable def chartResidual (D : Derivation F R R) {r k : ℕ} (T : MvPolynomial (Fin (r+1)) R)
    (J : Matrix (Fin (k+1)) N R) (B : Matrix N (Fin (k+1)) R) (E : Matrix I N R)
    (w : I → R) (i : I) : MvPolynomial (Fin (r+1)) R :=
  let A := B*J
  let L := E*A.adjugate*B
  (∑ j : Fin (k+1), C (L i j)*jetPolynomialNumerator D T k j.val) -
    C (w i*A.det) * (pderiv (Fin.last r) T)^(2*k)

theorem chartResidual_degree (D : Derivation F R R) {r k b : ℕ} (T : MvPolynomial (Fin (r+1)) R)
    (budget : T.totalDegree ≤ b) (J : Matrix (Fin (k+1)) N R) (B : Matrix N (Fin (k+1)) R)
    (E : Matrix I N R) (w : I → R) (i : I) : (chartResidual D T J B E w i).totalDegree ≤ 1+2*k*b := by
  apply (MvPolynomial.totalDegree_sub ..).trans (max_le _ _)
  · apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_mul ..).trans
    simpa using cleared_degree D T budget (Nat.le_of_lt_succ j.isLt)
  · apply (totalDegree_mul ..).trans
    simp only [totalDegree_C, zero_add]
    apply (totalDegree_pow ..).trans
    have h : (pderiv (Fin.last r) T).totalDegree ≤ b := by
      by_cases hz : pderiv (Fin.last r) T = 0
      · simp [hz]
      exact (partial_degree_drop T _ hz).le.trans budget
    exact (Nat.mul_le_mul_left _ h).trans (by omega)

theorem chartResidual_exact (D : Derivation F R R) {r k : ℕ} (T : MvPolynomial (Fin (r+1)) R)
    (J : Matrix (Fin (k+1)) N R) (B : Matrix N (Fin (k+1)) R) (E : Matrix I N R)
    (w : I → R) (f : R) (c : N → R) (i : I)
    (solution : eval (derivativeWord D f r) T = 0)
    (regular : eval (derivativeWord D f r) (pderiv (Fin.last r) T) ≠ 0)
    (minor : (B*J).det ≠ 0) (jets : ∀ j : Fin (k+1), D^[j.val] f = (J *ᵥ c) j) :
    eval (derivativeWord D f r) (chartResidual D T J B E w i) = 0 ↔ (E *ᵥ c) i = w i := by
  let A := B*J
  let S := eval (derivativeWord D f r) (pderiv (Fin.last r) T) ^ (2*k)
  let v (j : Fin (k+1)) := eval (derivativeWord D f r) (jetPolynomialNumerator D T k j.val)
  have hv : v = S • (J *ᵥ c) := by
    funext j
    simp only [v, reconstructed_derivative D f T solution (Nat.le_of_lt_succ j.isLt), jets j]
    rfl
  have hB : B *ᵥ v = S • (A *ᵥ c) := by rw [hv, mulVec_smul, mulVec_mulVec]
  have support := residual_support A c (B *ᵥ v) S hB minor (pow_ne_zero _ regular) E w i
  rw [mulVec_mulVec, mulVec_mulVec] at support
  simp only [chartResidual, map_sub, map_mul, map_sum, eval_C, map_pow]
  simpa [A, v, S, Matrix.mulVec, dotProduct, Matrix.mul_assoc, mul_assoc] using support

end EllipticCodes
