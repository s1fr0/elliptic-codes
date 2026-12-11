module

public import EllipticCodes.GeometricInterpolation

/-! Polynomial dependence of every scalar interpolation-matrix entry on
an affine challenge. Each entry has degree at most the zeroth jet exponent. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial Finset
open scoped Polynomial

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R]

noncomputable def lineTerm (D : Derivation F R R) (e : R →ₐ[F] F) (m : ℕ) {d : ℕ}
    (u v : F) (a : R) (b : Fin (d+1) → ℕ) (j : ℕ) : ContactPoly d F :=
  Polynomial.aeval (X none) (jetPolynomial D e m a) *
    ((C v)^j * (contactSubst u 0)^(b 0-j) * ((b 0).choose j : ContactPoly d F)) *
    ∏ i : Fin d, (X (some (some i)))^(b i.succ)

private theorem line_column_expansion (D : Derivation F R R) (e : R →ₐ[F] F)
    (m : ℕ) {d : ℕ} (u v z : F) (a : R) (b : Fin (d+1) → ℕ) :
    contactColumn D e m (u+z*v) a b =
      ∑ j ∈ range (b 0+1), z^j • lineTerm D e m u v a b j := by
  have swap : (contactSubst (u+z*v) 0 : ContactPoly d F) = C (z*v) + contactSubst u 0 := by
    simp [contactSubst]; ring
  rw [contactColumn, Fin.prod_univ_succ, swap, add_pow, sum_mul, mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [lineTerm, MvPolynomial.smul_eq_C_mul, map_pow, map_mul, mul_pow,
    contactSubst, Fin.cases_succ]
  ring

noncomputable def lineEntry (D : Derivation F R R) (e : R →ₐ[F] F) (m : ℕ)
    {d : ℕ} (u v : F) (a : R) (b : Fin (d+1) → ℕ) (s : ContactVar d →₀ ℕ) : Polynomial F :=
  ∑ j ∈ range (b 0+1), Polynomial.monomial j ((lineTerm D e m u v a b j).coeff s)

theorem lineEntry_degree (D : Derivation F R R) (e : R →ₐ[F] F) (m : ℕ)
    {d : ℕ} (u v : F) (a : R) (b : Fin (d+1) → ℕ) (s : ContactVar d →₀ ℕ) :
    (lineEntry D e m u v a b s).natDegree ≤ b 0 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_monomial_le _).trans (by simpa using hj)

theorem eval_lineEntry (D : Derivation F R R) (e : R →ₐ[F] F) (m : ℕ)
    {d : ℕ} (u v z : F) (a : R) (b : Fin (d+1) → ℕ) (s : ContactVar d →₀ ℕ) :
    (lineEntry D e m u v a b s).eval z = (contactColumn D e m (u+z*v) a b).coeff s := by
  rw [line_column_expansion]
  simp [lineEntry, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm]

end EllipticCodes
