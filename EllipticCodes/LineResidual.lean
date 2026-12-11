module

public import EllipticCodes.ParameterChart
public import EllipticCodes.GlobalJetMatrix

/-! Coordinate residuals for a line of received words. The single extra
variable encodes the common challenge in every coordinate. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial Matrix
open scoped Matrix

variable {F R N I : Type*} [Field F] [CommRing R] [IsDomain R] [Algebra F R]
  [Fintype N] [DecidableEq N]

noncomputable def paramResidual (D : Derivation F R R) {r k : ℕ} (T : MvPolynomial (Option (Fin (r+1))) R)
    (J : Matrix (Fin (k+1)) N R) (B : Matrix N (Fin (k+1)) R) (E : Matrix I N R)
    (u v : I → R) (i : I) : MvPolynomial (Option (Fin (r+1))) R :=
  let A := B*J
  let L := E*A.adjugate*B
  (∑ j : Fin (k+1), C (L i j)*paramNumerator D T k j.val) -
    (C (u i)+X none*C (v i)) * C A.det * (pderiv (some (Fin.last r)) T)^(2*k)

theorem paramResidual_degree (D : Derivation F R R) {r k b : ℕ} (T : MvPolynomial (Option (Fin (r+1))) R)
    (budget : T.totalDegree ≤ b) (J : Matrix (Fin (k+1)) N R) (B : Matrix N (Fin (k+1)) R)
    (E : Matrix I N R) (u v : I → R) (i : I) : (paramResidual D T J B E u v i).totalDegree ≤ 1+2*k*b := by
  apply (MvPolynomial.totalDegree_sub ..).trans (max_le _ _)
  · apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_mul ..).trans
    simpa using param_cleared_degree D T budget (Nat.le_of_lt_succ j.isLt)
  · apply (totalDegree_mul ..).trans
    have wdeg : ((C (u i)+X none*C (v i) : MvPolynomial (Option (Fin (r+1))) R) *
        C (B*J).det).totalDegree ≤ 1 := by
      apply (totalDegree_mul ..).trans
      simp only [totalDegree_C,add_zero]
      apply (totalDegree_add ..).trans (max_le (by simp) _)
      exact (totalDegree_mul ..).trans (by simp)
    have sep : (pderiv (some (Fin.last r)) T).totalDegree ≤ b := by
      by_cases hz : pderiv (some (Fin.last r)) T = 0
      · simp [hz]
      exact (partial_degree_drop T _ hz).le.trans budget
    exact Nat.add_le_add wdeg ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ sep))

theorem paramResidual_exact (D : Derivation F R R) {r k : ℕ} (T : MvPolynomial (Option (Fin (r+1))) R)
    (J : Matrix (Fin (k+1)) N R) (B : Matrix N (Fin (k+1)) R) (E : Matrix I N R)
    (u v : I → R) (z : F) (f : R) (c : N → R) (i : I)
    (solution : eval (paramWord D z f r) T = 0)
    (regular : eval (paramWord D z f r) (pderiv (some (Fin.last r)) T) ≠ 0)
    (minor : (B*J).det ≠ 0) (jets : ∀ j : Fin (k+1), D^[j.val] f = (J *ᵥ c) j) :
    eval (paramWord D z f r) (paramResidual D T J B E u v i) = 0 ↔ (E *ᵥ c) i = u i+algebraMap F R z*v i := by
  let A := B*J
  let S := eval (paramWord D z f r) (pderiv (some (Fin.last r)) T) ^ (2*k)
  let jetsCleared (j : Fin (k+1)) := eval (paramWord D z f r) (paramNumerator D T k j.val)
  have hv : jetsCleared = S • (J *ᵥ c) := by
    funext j
    simp only [jetsCleared, param_reconstructed_derivative D z f T solution (Nat.le_of_lt_succ j.isLt), jets j]
    rfl
  have hB : B *ᵥ jetsCleared = S • (A *ᵥ c) := by rw [hv, mulVec_smul, mulVec_mulVec]
  have support := residual_support A c (B *ᵥ jetsCleared) S hB minor (pow_ne_zero _ regular) E (fun i => u i+algebraMap F R z*v i) i
  rw [mulVec_mulVec, mulVec_mulVec] at support
  simp only [paramResidual, map_sub, map_mul, map_sum, eval_C, eval_X, map_add, map_pow]
  simpa [A, jetsCleared, paramWord, S, Matrix.mulVec, dotProduct, Matrix.mul_assoc, mul_assoc] using support

end EllipticCodes

