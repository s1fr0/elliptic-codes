module

public import EllipticCodes.InvariantDifferential
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Weighted local interpolation constraints force multiplicity at the
matching coordinates. The global implication uses the curve's norm degree. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial
open scoped Polynomial

variable {F R σ : Type*} [Field F] [CommRing R] [Algebra F R]

theorem weighted_contact (m d : ℕ) (t e : σ) (distinct : t ≠ e)
    (Q : MvPolynomial σ F) (u : σ → R) (b : R) (nilpotent : (u t)^m = 0)
    (remainder : u e = (u t)^d * b)
    (constraints : ∀ a ∈ Q.support, m ≤ a t + d * a e) : aeval u Q = 0 := by
  classical
  rw [Q.as_sum, map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  rw [aeval_monomial]
  let f (i : σ) (j : ℕ) := (u i)^j
  have f0 : ∀ i, f i 0 = 1 := fun _ => pow_zero _
  have split₁ := a.mul_prod_erase' t f f0
  have split₂ := (a.erase t).mul_prod_erase' e f f0
  rw [Finsupp.erase_ne distinct.symm] at split₂
  change algebraMap F R (Q.coeff a) * a.prod f = 0
  rw [← split₁, ← split₂]
  change _ * ((u t)^(a t) * ((u e)^(a e) * _)) = 0
  have hp : (u t)^(a t+d*a e) = 0 := by
    rw [← Nat.add_sub_of_le (constraints a ha), pow_add, nilpotent, zero_mul]
  rw [remainder, mul_pow, ← pow_mul]
  rw [mul_assoc ((u t)^(d*a e)), ← mul_assoc ((u t)^(a t)), ← pow_add, hp, zero_mul, mul_zero]

theorem localJet_eq_zero_iff {p m : ℕ} [CharP F p] (D : Derivation F R R) (e : R →ₐ[F] F)
    (hm : m ≤ p) (f : R) : localJet D e m hm f = 0 ↔ ∀ j < m, e (D^[j] f) = 0 := by
  change AdjoinRoot.mk _ _ = 0 ↔ _
  rw [AdjoinRoot.mk_eq_zero, Polynomial.X_pow_dvd_iff]
  constructor <;> intro h j hj
  · have zero := h j hj
    rw [coeff_jetPolynomial D e hj, localCoefficient, div_eq_zero_iff] at zero
    exact zero.resolve_right (factorial_cast_nonzero (K := F) (hj.trans_le hm))
  · simp [coeff_jetPolynomial D e hj, localCoefficient, h j hj]

/-- An interpolant meeting the weighted contact constraints at enough
points specializes to the zero element of the Weierstrass coordinate ring. -/
theorem specialization_vanishes {ι : Type*} [Fintype ι] {p m d : ℕ} [CharP F p]
    (W : WeierstrassCurve.Affine F) (P : ι → {xy : F × F // W.Equation xy.1 xy.2})
    (distinct : Function.Injective P) (smooth : ∀ i, W.Nonsingular (P i).val.1 (P i).val.2)
    (hm : m ≤ p) (hm' : 1 < m) (g : W.CoordinateRing)
    (budget : (Algebra.norm F[X] g).natDegree < Fintype.card ι * m)
    (t e : σ) (different : t ≠ e) (Q : ι → MvPolynomial σ F) (u : ι → σ → JetRing F m)
    (rem : ι → JetRing F m) (nilpotent : ∀ i, (u i t)^m = 0)
    (remainder : ∀ i, u i e = (u i t)^d * rem i)
    (constraints : ∀ i a, a ∈ (Q i).support → m ≤ a t + d*a e)
    (localExpansion : ∀ i, localJet (invariantDerivation W) (pointEval W (P i)) m hm g =
      aeval (u i) (Q i)) : g = 0 := by
  by_contra h
  apply budget.not_ge (smooth_jet_bound W P distinct smooth hm hm' h _)
  intro i
  apply (localJet_eq_zero_iff _ _ hm _).mp
  rw [localExpansion]
  exact weighted_contact m d t e different (Q i) (u i) (rem i) (nilpotent i)
    (remainder i) (constraints i)

end EllipticCodes
