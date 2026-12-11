module

public import EllipticCodes.ContactEnvelope
public import EllipticCodes.Interpolation

/-! The scalar interpolation matrix on a prescribed domain. Rows record the
retained Taylor coefficient, the auxiliary exponent and the higher-jet
exponents. Every close candidate annihilates the same kernel vector. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial Finset

variable {F R I J : Type*} [Field F] [CommRing R] [Algebra F R] [Fintype I] [Fintype J]

abbrev ContactRow (h W : ℕ) :=
  Fin ((h+1)^3) × Fin ((h+1)^2) × Fin (2*(h+1)^3) × Lattice.Weighted h (W+(h+1)^3)

noncomputable def rowExponent {h W : ℕ} (r : ContactRow h W) : ContactVar (h+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Option.elim' r.1.val (Option.elim' r.2.1.val
    (Fin.cases r.2.2.1.val r.2.2.2.val)))

theorem retained_row {h W : ℕ} (D : Derivation F R R) (e : R →ₐ[F] F) (w : F) (a : R)
    (b : Fin ((h+1)+1) → ℕ) (first : b (0 : Fin (h+1)).succ ≤ (h+1)^3)
    (higher : Lattice.weight (fun j : Fin h => b j.succ.succ) ≤ W)
    (s : ContactVar (h+1) →₀ ℕ) (hs : s ∈ (contactColumn D e ((h+1)^3) w a b).support)
    (keep : s none + (h+1)*s (some none) < (h+1)^3) :
    ∃ r : ContactRow h W, rowExponent r = s := by
  obtain ⟨lo, hi⟩ := column_envelope D e _ w a b s hs
  have t : s none < (h+1)^3 := by omega
  have aux : s (some none) < (h+1)^2 := Nat.lt_of_mul_lt_mul_left
    (show (h+1)*s (some none) < (h+1)*(h+1)^2 from
      (Nat.le_add_left _ _).trans_lt (keep.trans_eq (by ring)))
  refine ⟨(⟨_, t⟩, ⟨_, aux⟩, ⟨s (some (some 0)), by omega⟩,
    ⟨highPart s, hi.trans (Nat.add_le_add higher t.le)⟩), ?_⟩
  ext x
  cases x with
  | none => rfl
  | some x =>
    cases x with
    | none => rfl
    | some j => exact Fin.cases rfl (fun _ => rfl) j

private noncomputable def rowMap {h W : ℕ} (col : I → J → ContactPoly (h+1) F) :
    (J → F) →ₗ[F] (I → ContactRow h W → F) where
  toFun c i r := ∑ j, c j * (col i j).coeff (rowExponent r)
  map_add' c c' := by ext i r; simp [add_mul, sum_add_distrib]
  map_smul' z c := by ext i r; simp [mul_assoc, mul_sum]

/-- Construct one scalar interpolant simultaneously at all prescribed points,
with the local substitution, the retained rows and their dimensions explicit. -/
theorem scalar_interpolation_kernel {h W p : ℕ} [CharP F p]
    (D : Derivation F R R) (e : I → R →ₐ[F] F) (w : I → F)
    (a : J → R) (b : J → Fin ((h+1)+1) → ℕ)
    (first : ∀ j, b j (0 : Fin (h+1)).succ ≤ (h+1)^3)
    (higher : ∀ j, Lattice.weight (fun i : Fin h => b j i.succ.succ) ≤ W)
    (prec : (h+1)^3 ≤ p) (order : h+1 < (h+1)^3)
    (surplus : Fintype.card I * (2*(h+1)^8*Fintype.card (Lattice.Weighted h (W+(h+1)^3))) <
      Fintype.card J) :
    ∃ c : J → F, c ≠ 0 ∧ ∀ (f : R) (i : I), e i f = w i →
      localJet D (e i) ((h+1)^3) prec (∑ j, c j • specializeColumn D f (a j) (b j)) = 0 := by
  classical
  let m := (h+1)^3
  let col (i : I) (j : J) := contactColumn D (e i) m (w i) (a j) (b j)
  have dim : Fintype.card (ContactRow h W) =
      2*(h+1)^8*Fintype.card (Lattice.Weighted h (W+m)) := by
    simp only [ContactRow, Fintype.card_prod, Fintype.card_fin, m]
    ring
  obtain ⟨c, hc, kernel⟩ := interpolation_kernel (rowMap (W := W) col)
    (by simpa [Module.finrank_pi_fintype, dim] using surplus)
  refine ⟨c, hc, ?_⟩
  intro f i matchAt
  apply interpolated_jet_vanishes D (e i) f order prec c a b
  rw [matchAt]
  intro s hs
  by_contra! low
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp (support_sum hs)
  have inCol := MvPolynomial.support_smul hj
  obtain ⟨r, hr⟩ := retained_row D (e i) (w i) (a j) (b j) (first j) (higher j) s inCol low
  have zero := congrFun (congrFun kernel i) r
  change (∑ j, c j * (col i j).coeff (rowExponent r)) = 0 at zero
  rw [hr] at zero
  exact (MvPolynomial.mem_support_iff.mp hs) (by simpa [col, coeff_sum, coeff_smul] using zero)

end EllipticCodes
