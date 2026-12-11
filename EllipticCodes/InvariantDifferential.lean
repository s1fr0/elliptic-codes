module

public import EllipticCodes.LocalJets
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.Tactic.Ring

/-! The nonvanishing Weierstrass derivation on the affine coordinate ring
and simultaneous multiplicity zero bounds on smooth evaluation domains. -/

@[expose] public section

namespace EllipticCodes

open Polynomial WeierstrassCurve.Affine
open scoped Polynomial Polynomial.Bivariate

variable {F : Type*} [Field F]
variable (W : WeierstrassCurve.Affine F)

noncomputable def partialX : Derivation F F[X][Y] F[X][Y] :=
  PolynomialModule.equivPolynomialSelf.compDer (derivative' (R := F)).mapCoeffs

noncomputable def partialY : Derivation F F[X][Y] F[X][Y] :=
  (derivative' (R := F[X])).restrictScalars F

private theorem partialX_C (a : F[X]) : partialX (C a) = C (derivative a) := by
  simp [partialX]

private theorem partialX_Y : partialX (Y : F[X][Y]) = 0 := by simp [partialX]

private theorem partialX_weierstrass : partialX W.polynomial = W.polynomialX := by
  simp [WeierstrassCurve.Affine.polynomial, polynomialX, Derivation.leibniz_pow,
    Derivation.leibniz, partialX_C, partialX_Y, smul_eq_mul, map_ofNat]
  ring

private theorem partialY_weierstrass : partialY W.polynomial = W.polynomialY := by
  simp [partialY, WeierstrassCurve.Affine.polynomial, polynomialY, derivative_mul, derivative_pow, map_ofNat]

noncomputable def ambientVectorField : Derivation F F[X][Y] F[X][Y] :=
  W.polynomialY • partialX - W.polynomialX • partialY

private theorem ambient_preserves_equation : ambientVectorField W W.polynomial = 0 := by
  simp [ambientVectorField, partialX_weierstrass, partialY_weierstrass, smul_eq_mul, mul_comm]

noncomputable def toCurve : F[X][Y] →ₐ[F] W.CoordinateRing :=
  (AdjoinRoot.mkₐ W.polynomial).restrictScalars F

theorem tangentToIdeal (a : F[X][Y]) (ha : toCurve W a = 0) :
    toCurve W (ambientVectorField W a) = 0 := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_eq_zero.mp ha
  rw [Derivation.leibniz, ambient_preserves_equation, smul_zero, add_zero, smul_eq_mul, map_mul]
  change (AdjoinRoot.mk _ W.polynomial) * _ = 0
  rw [AdjoinRoot.mk_self, zero_mul]

noncomputable def invariantDerivation : Derivation F W.CoordinateRing W.CoordinateRing :=
  Derivation.liftOfSurjective (f := toCurve W) (AdjoinRoot.mk_surjective) (tangentToIdeal W)

theorem invariantDerivation_mk (a : F[X][Y]) :
    invariantDerivation W (CoordinateRing.mk W a) = CoordinateRing.mk W (ambientVectorField W a) :=
  Derivation.liftOfSurjective_apply (f := toCurve W) AdjoinRoot.mk_surjective (tangentToIdeal W) a

private theorem pointEval_mk (P : {xy : F × F // W.Equation xy.1 xy.2}) (a : F[X][Y]) :
    pointEval W P (CoordinateRing.mk W a) = a.evalEval P.val.1 P.val.2 := by
  change a.eval₂ (evalRingHom P.val.1) P.val.2 = _
  rw [eval₂_evalRingHom]

private theorem smooth_uniformizer (P : {xy : F × F // W.Equation xy.1 xy.2})
    (smooth : W.Nonsingular P.val.1 P.val.2) :
    ∃ u, pointEval W P u = 0 ∧ pointEval W P (invariantDerivation W u) ≠ 0 := by
  have dx : ambientVectorField W (C (X : F[X])) = W.polynomialY := by
    simp [ambientVectorField, partialX_C, partialY, smul_eq_mul]
  have dy : ambientVectorField W (Y : F[X][Y]) = -W.polynomialX := by
    simp [ambientVectorField, partialX_Y, partialY, smul_eq_mul]
  have center (a : W.CoordinateRing) (h : pointEval W P (invariantDerivation W a) ≠ 0) :
      ∃ u, pointEval W P u = 0 ∧ pointEval W P (invariantDerivation W u) ≠ 0 :=
    ⟨a - algebraMap F _ (pointEval W P a), by simp, by simpa using h⟩
  obtain h | h := smooth.2
  · apply center (CoordinateRing.mk W Y)
    rwa [invariantDerivation_mk, dy, map_neg, map_neg, neg_ne_zero, pointEval_mk]
  · apply center (CoordinateRing.mk W (C X))
    rwa [invariantDerivation_mk, dx, pointEval_mk]

/-- Multiplicity zero bound on any distinct smooth Weierstrass domain,
including vertical tangents (y = 0) and the endpoint m = p. -/
theorem smooth_jet_bound {ι : Type*} [Fintype ι] {p m : ℕ} [CharP F p]
    (P : ι → {xy : F × F // W.Equation xy.1 xy.2}) (distinct : Function.Injective P)
    (smooth : ∀ i, W.Nonsingular (P i).val.1 (P i).val.2) (hm : m ≤ p) (hm' : 1 < m)
    {f : W.CoordinateRing} (hf : f ≠ 0)
    (vanishes : ∀ i j, j < m → pointEval W (P i) ((invariantDerivation W)^[j] f) = 0) :
    Fintype.card ι * m ≤ (Algebra.norm F[X] f).natDegree :=
  elliptic_jet_bound W _ P distinct hm hm' (fun i => smooth_uniformizer W (P i) (smooth i)) hf vanishes

end EllipticCodes
