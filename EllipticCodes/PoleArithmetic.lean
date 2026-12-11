module

public import EllipticCodes.Messages
public import EllipticCodes.VectorField

/-! Compatibility between the normal-form derivation and the invariant derivation on
a short Weierstrass coordinate ring, together with norm-degree pole bounds. -/

@[expose] public section

namespace EllipticCodes

open Polynomial WeierstrassCurve.Affine Finset
open scoped Polynomial Polynomial.Bivariate

variable {F : Type*} [Field F]

def shortModel (a b : F) : WeierstrassCurve.Affine F := ⟨0,0,0,a,b⟩
noncomputable def shortCubic (a b : F) : F[X] := X^3+C a*X+C b
noncomputable def regularFunction (W : WeierstrassCurve.Affine F) (z : VectorField.Normal F) :
    W.CoordinateRing := z.1 • 1 + z.2 • CoordinateRing.mk W Y

private theorem short_cubic_degree (a b : F) : (shortCubic a b).natDegree = 3 := by
  have low : (C a*X + C b).natDegree < 3 := by
    apply lt_of_le_of_lt (natDegree_add_le ..)
    apply max_lt
    · exact (natDegree_mul_le ..).trans_lt (by simp)
    · simp
  rw [shortCubic, add_assoc, natDegree_add_eq_left_of_natDegree_lt (by simpa using low)]
  simp

private theorem regular_poleBound (W : WeierstrassCurve.Affine F) (z : VectorField.Normal F) (k : ℕ) :
    PoleBound W k (regularFunction W z) ↔ VectorField.NormalPoleBound 1 k z := by
  rw [regularFunction, poleBound_normalForm]
  unfold VectorField.NormalPoleBound
  constructor <;> rintro ⟨hp,hq⟩
  · constructor
    · by_cases h : z.1 = 0
      · exact Or.inl h
      right
      rw [degree_eq_natDegree h, two_nsmul] at hp
      norm_cast at hp
      omega
    · by_cases h : z.2 = 0
      · exact Or.inl h
      right
      rw [degree_eq_natDegree h, two_nsmul] at hq
      norm_cast at hq
      omega
  · constructor
    · rcases hp with h | h
      · simp [h]
      by_cases zero : z.1 = 0
      · simp [zero]
      rw [degree_eq_natDegree zero, two_nsmul]
      norm_cast
      omega
    · rcases hq with h | h
      · simp [h]
      by_cases zero : z.2 = 0
      · simp [zero]
      rw [degree_eq_natDegree zero, two_nsmul]
      norm_cast
      omega

theorem short_derivation (a b : F) (z : VectorField.Normal F) :
    invariantDerivation (shortModel a b) (regularFunction (shortModel a b) z) =
      regularFunction (shortModel a b) (VectorField.deriv (shortCubic a b) z) := by
  let W := shortModel a b
  let M := CoordinateRing.mk W
  have eq : M Y ^ 2 = M (C (shortCubic a b)) := by
    have hz : M W.polynomial = 0 := AdjoinRoot.mk_self
    have equation : W.polynomial = Y^2 - C (shortCubic a b) := by
      simp [W, WeierstrassCurve.Affine.polynomial, shortModel, shortCubic]
    have mapped := (congrArg M equation).symm.trans hz
    rwa [map_sub, map_pow, sub_eq_zero] at mapped
  have lift (x : VectorField.Normal F) : regularFunction W x = M (C x.1+C x.2*Y) := by
    simp [M, regularFunction, CoordinateRing.smul]
  change invariantDerivation W (regularFunction W z) = regularFunction W _
  rw [lift, invariantDerivation_mk, lift]
  have px (p : F[X]) : partialX (C p) = C p.derivative := by simp [partialX]
  have py : partialX (Y : F[X][Y]) = 0 := by simp [partialX]
  change M (ambientVectorField W _) = _
  have ax : W.polynomialX = -C (shortCubic a b).derivative := by
    simp [W, shortModel, polynomialX, shortCubic, derivative_mul, derivative_pow, map_ofNat]
  have ay : W.polynomialY = 2*Y := by simp [W, shortModel, polynomialY, map_ofNat]
  simp [M, ambientVectorField, Derivation.leibniz, px, py, partialY, smul_eq_mul,
    ax, ay, VectorField.deriv, map_ofNat] at eq ⊢
  linear_combination 2 * (AdjoinRoot.of W.polynomial z.2.derivative) * eq

theorem short_iterated_pole (a b : F) {k : ℕ} {f : (shortModel a b).CoordinateRing}
    (hf : PoleBound (shortModel a b) k f) (j : ℕ) :
    PoleBound (shortModel a b) (k+j) ((invariantDerivation (shortModel a b))^[j] f) := by
  let W := shortModel a b
  obtain ⟨u,v,rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  let z : VectorField.Normal F := (u,v)
  have mapIter (l : ℕ) : (invariantDerivation W)^[l] (regularFunction W z) =
      regularFunction W ((VectorField.deriv (shortCubic a b))^[l] z) := by
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', ih, short_derivation, Function.iterate_succ_apply']
  change PoleBound W (k+j) ((invariantDerivation W)^[j] (regularFunction W z))
  rw [mapIter, regular_poleBound]
  have B := (regular_poleBound W z k).mp hf
  simpa using VectorField.iterated_poleBound (shortCubic a b) (g := 1) (by decide)
    (short_cubic_degree a b) B j

variable (W : WeierstrassCurve.Affine F)

theorem poleBound_mul {k l : ℕ} {f g : W.CoordinateRing} (hf : PoleBound W k f)
    (hg : PoleBound W l g) : PoleBound W (k+l) (f*g) := by
  unfold PoleBound at *
  rw [map_mul, degree_mul, Nat.cast_add]
  exact add_le_add hf hg

theorem poleBound_pow {k : ℕ} {f : W.CoordinateRing} (hf : PoleBound W k f) (j : ℕ) :
    PoleBound W (j*k) (f^j) := by
  induction j with
  | zero => simp [PoleBound]
  | succ j ih => simpa [pow_succ, Nat.succ_mul] using poleBound_mul W ih hf

theorem poleBound_prod {ι : Type*} (s : Finset ι) (k : ι → ℕ) (f : ι → W.CoordinateRing)
    (hf : ∀ i, PoleBound W (k i) (f i)) : PoleBound W (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PoleBound]
  | insert i s hi ih => simpa [hi] using poleBound_mul W (hf i) ih

theorem poleBound_sum {ι : Type*} [Fintype ι] (k : ℕ) (f : ι → W.CoordinateRing)
    (hf : ∀ i, PoleBound W k (f i)) (c : ι → F) : PoleBound W k (∑ i, c i • f i) := by
  choose u hu using fun i => (messageFunction_range W k _).mpr (hf i)
  apply (messageFunction_range W k _).mp
  refine ⟨∑ i, c i • u i, ?_⟩
  simp [hu]

end EllipticCodes
