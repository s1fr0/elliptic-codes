module

public import EllipticCodes.LineColumn
public import EllipticCodes.PolynomialMatrix

/-! One primitive tuple of coefficient polynomials supplies the local
vanishing conditions for every base-field challenge on a received line. -/

@[expose] public section

namespace EllipticCodes

open Finset MvPolynomial
open scoped Polynomial

variable {F R I J : Type*} [Field F] [CommRing R] [Algebra F R] [Fintype I] [Fintype J]

theorem line_interpolation_kernel {h W B p : ℕ} [CharP F p]
    (D : Derivation F R R) (e : I → R →ₐ[F] F) (u v : I → F)
    (a : J → R) (b : J → Fin ((h+1)+1) → ℕ) (input : ∀ j, b j 0 ≤ B)
    (first : ∀ j, b j (0 : Fin (h+1)).succ ≤ (h+1)^3)
    (higher : ∀ j, Lattice.weight (fun i : Fin h => b j i.succ.succ) ≤ W)
    (prec : (h+1)^3 ≤ p) (order : h+1 < (h+1)^3)
    (surplus : 2 * Fintype.card I * (2*(h+1)^8*Fintype.card (Lattice.Weighted h (W+(h+1)^3))) <
      Fintype.card J) :
    ∃ c t : J → Polynomial F, (∀ j, (c j).natDegree ≤ B) ∧ (∑ j, t j*c j = 1) ∧
      ∀ (z : F) (f : R) (i : I), e i f = u i+z*v i →
      localJet D (e i) ((h+1)^3) prec (∑ j, (c j).eval z • specializeColumn D f (a j) (b j)) = 0 := by
  classical
  let m := (h+1)^3
  let M (g : I × ContactRow h W) (j : J) :=
    lineEntry D (e g.1) m (u g.1) (v g.1) (a j) (b j) (rowExponent g.2)
  have dim : Fintype.card (I × ContactRow h W) =
      Fintype.card I*(2*(h+1)^8*Fintype.card (Lattice.Weighted h (W+m))) := by
    simp only [ContactRow, Fintype.card_prod, Fintype.card_fin, m]
    ring
  obtain ⟨c,t,deg,prim,kernel⟩ := bounded_polynomial_kernel B M
    (fun i j => (lineEntry_degree ..).trans (input j)) (by simpa [dim,m,Nat.mul_assoc] using surplus)
  refine ⟨c,t,deg,prim,?_⟩
  intro z f i matchAt
  apply interpolated_jet_vanishes D (e i) f order prec _ a b
  rw [matchAt]
  intro s hs
  by_contra! low
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp (support_sum hs)
  obtain ⟨r, hr⟩ := retained_row D (e i) _ (a j) (b j) (first j) (higher j) s (support_smul hj) low
  have zero := congrArg (Polynomial.eval z) (kernel (i,r))
  simp only [M, Polynomial.eval_finsetSum, Polynomial.eval_mul, eval_lineEntry, hr, Polynomial.eval_zero] at zero
  exact (MvPolynomial.mem_support_iff.mp hs) (by
    simpa only [coeff_sum, coeff_smul, smul_eq_mul, mul_comm] using zero)

end EllipticCodes
