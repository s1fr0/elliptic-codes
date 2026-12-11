module

public import EllipticCodes.Messages
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Linear recovery at a variable center. Any constant left inverse of the
jet matrix at one point gives a square matrix with nonzero determinant over
the curve. Adjugate reconstruction preserves the exact support. -/

@[expose] public section

namespace EllipticCodes

open Matrix
open scoped Matrix

variable {F R K m n ι : Type*} [Field F] [CommRing R] [Algebra F R]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem invertible_jet_combination (e : R →ₐ[F] F) (A : Matrix m n R)
    (injective : Function.Injective ((A.map e).mulVec)) :
    ∃ B : Matrix n m F, B * A.map e = 1 ∧ ((B.map (algebraMap F R)) * A).det ≠ 0 := by
  let M := A.map e
  obtain ⟨L, hL⟩ := M.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injective)
  let B := LinearMap.toMatrix' L
  have inv : B * M = 1 := by
    change L.comp (Matrix.toLin' M) = LinearMap.id at hL
    have eq := congrArg LinearMap.toMatrix' hL
    simpa [B, LinearMap.toMatrix'_comp] using eq
  refine ⟨B, inv, ?_⟩
  intro zero
  have bad := congrArg e zero
  rw [map_zero, e.map_det] at bad
  have evaluates : (((B.map (algebraMap F R)) * A).map e) = B * M := by
    ext i j
    simp [Matrix.mul_apply, M]
  change (((B.map (algebraMap F R)) * A).map e).det = 0 at bad
  rw [evaluates, inv, det_one] at bad
  exact one_ne_zero bad

variable [CommRing K]

/-- Evaluated cleared jets give scaled coefficients in the whole message
basis, even in positive characteristic. -/
theorem adjugate_recovery (A : Matrix n n K) (c j : n → K) (s : K)
    (jets : j = s • (A *ᵥ c)) : A.adjugate *ᵥ j = (A.det * s) • c := by
  rw [jets, mulVec_smul, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
    smul_smul, mul_comm]

/-- Scaling by the common nonzero determinant and separant power preserves
exact coordinatewise agreement with the received word. -/
theorem residual_support [IsDomain K] (A : Matrix n n K) (c j : n → K) (s : K)
    (jets : j = s • (A *ᵥ c)) (invertible : A.det ≠ 0) (regular : s ≠ 0)
    (evalMatrix : Matrix ι n K) (word : ι → K) (i : ι) :
    (evalMatrix *ᵥ (A.adjugate *ᵥ j)) i - word i * (A.det * s) = 0 ↔
      (evalMatrix *ᵥ c) i = word i := by
  rw [adjugate_recovery A c j s jets, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have nonzero := mul_ne_zero invertible regular
  rw [mul_comm (word i), ← mul_sub, mul_eq_zero, sub_eq_zero]
  simp [nonzero]

end EllipticCodes
