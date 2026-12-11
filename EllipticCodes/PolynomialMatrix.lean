module

public import EllipticCodes.Interpolation
public import Mathlib.RingTheory.Polynomial.DegreeLT

/-! A surplus of columns over twice the number of polynomial rows gives
one primitive kernel vector of bounded challenge degree. -/

@[expose] public section

namespace EllipticCodes

open Polynomial Finset Module
open scoped Polynomial

variable {F I J : Type*} [Field F] [Fintype I] [Fintype J]

private theorem degreeLT_bound {B : ℕ} (v : degreeLT F (B+1)) : (v : F[X]).natDegree ≤ B := by
  by_cases z : (v : F[X]) = 0
  · simp [z]
  have h := mem_degreeLT.mp v.property
  rw [degree_eq_natDegree z] at h
  exact Nat.le_of_lt_succ (by exact_mod_cast h)

private noncomputable def polynomialRows (B : ℕ) (M : I → J → F[X]) (deg : ∀ i j, (M i j).natDegree ≤ B) :
    (J → degreeLT F (B+1)) →ₗ[F] (I → degreeLT F (2*B+1)) where
  toFun c i := ⟨∑ j, M i j*(c j : F[X]), by
    apply mem_degreeLT.mpr
    apply lt_of_le_of_lt (degree_le_natDegree ..)
    apply WithBot.coe_lt_coe.mpr
    apply Nat.lt_succ_of_le
    apply natDegree_sum_le_of_forall_le
    intro j _
    apply (natDegree_mul_le ..).trans
    exact (Nat.add_le_add (deg i j) (degreeLT_bound (c j))).trans_eq (by omega)⟩
  map_add' c d := by ext i : 1; apply Subtype.ext; simp [mul_add, sum_add_distrib]
  map_smul' z c := by ext i : 1; apply Subtype.ext; simp [Finset.smul_sum]

theorem bounded_polynomial_kernel (B : ℕ) (M : I → J → F[X]) (deg : ∀ i j, (M i j).natDegree ≤ B)
    (surplus : 2*Fintype.card I < Fintype.card J) :
    ∃ c t : J → F[X], (∀ j, (c j).natDegree ≤ B) ∧ (∑ j, t j*c j = 1) ∧
      ∀ i, ∑ j, M i j*c j = 0 := by
  classical
  have size (n : ℕ) : finrank F (degreeLT F n) = n := by
    rw [finrank_eq_card_basis (degreeLT.basis F n),Fintype.card_fin]
  obtain ⟨v,nz,kernel⟩ := interpolation_kernel (polynomialRows B M deg)
    (by simpa [finrank_pi_fintype, size, mul_comm] using
      line_unknowns_exceed_constraints (Fintype.card J) (Fintype.card I) B surplus)
  have nn : ∃ j, (v j : F[X]) ≠ 0 := by
    by_contra! zero
    exact nz (funext fun j => Subtype.ext (zero j))
  obtain ⟨g,c,t,hg,split,primitive,bounds⟩ := primitive_coefficients (fun j => (v j : F[X])) nn
  refine ⟨c,t,?_,primitive,?_⟩
  · intro j
    exact (bounds j).trans (degreeLT_bound (v j))
  · intro i
    have row := congrArg (fun f : I → degreeLT F (2*B+1) => (f i : F[X])) kernel
    change (∑ j, M i j*(v j : F[X])) = 0 at row
    simp_rw [split] at row
    apply (mul_left_cancel₀ hg)
    simpa [mul_sum, mul_left_comm, mul_assoc] using row

end EllipticCodes
