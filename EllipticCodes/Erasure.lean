module

public import EllipticCodes.Curve
public import EllipticCodes.Decoding

/-! Uniqueness on k+1 positions for the full elliptic pole-order basis. -/

@[expose] public section

namespace EllipticCodes

open Polynomial
open scoped Polynomial Polynomial.Bivariate
open WeierstrassCurve.Affine

variable {F I : Type*} [Field F] (W : WeierstrassCurve.Affine F)

/-- Pole-order bound at infinity via norm degree; the zero function is
included through the convention that the degree of 0 is ⊥. -/
def PoleBound (k : ℕ) (f : W.CoordinateRing) : Prop :=
  (Algebra.norm F[X] f).degree ≤ k

theorem poleBound_normalForm (k : ℕ) (p q : F[X]) :
    PoleBound W k (p • 1 + q • CoordinateRing.mk W Y) ↔
    2 • p.degree ≤ k ∧ 2 • q.degree + 3 ≤ k := by
  rw [PoleBound, CoordinateRing.degree_norm_smul_basis, max_le_iff]

theorem poleBound_sub {k : ℕ} {f g : W.CoordinateRing}
    (hf : PoleBound W k f) (hg : PoleBound W k g) : PoleBound W k (f-g) := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  obtain ⟨r, s, rfl⟩ := CoordinateRing.exists_smul_basis_eq g
  rw [poleBound_normalForm] at hf hg
  rw [show (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) -
      (r • 1 + s • CoordinateRing.mk W Y) =
      (p-r) • 1 + (q-s) • CoordinateRing.mk W Y by simp [sub_smul]; abel,
    poleBound_normalForm]
  constructor
  · rcases le_total p.degree r.degree with h | h
    · exact (nsmul_le_nsmul_right ((degree_sub_le ..).trans (max_eq_right h).le) 2).trans hg.1
    · exact (nsmul_le_nsmul_right ((degree_sub_le ..).trans (max_eq_left h).le) 2).trans hf.1
  · rcases le_total q.degree s.degree with h | h
    · exact (add_le_add (nsmul_le_nsmul_right
        ((degree_sub_le ..).trans (max_eq_right h).le) 2) (le_refl 3)).trans hg.2
    · exact (add_le_add (nsmul_le_nsmul_right
        ((degree_sub_le ..).trans (max_eq_left h).le) 2) (le_refl 3)).trans hf.2

/-- Erasure recovery on arbitrary distinct affine evaluation points. -/
theorem unique_on_positions (P : I → {xy : F × F // W.Equation xy.1 xy.2})
    (distinct : Function.Injective P) {k : ℕ} {f g : W.CoordinateRing}
    (hf : PoleBound W k f) (hg : PoleBound W k g) (s : Finset I) (hs : k < s.card)
    (equal : ∀ i ∈ s, pointEval W (P i) f = pointEval W (P i) g) : f = g := by
  by_contra h
  have bound := zeros_on_domain W (fun i : s => P i) (distinct.comp Subtype.val_injective)
    (sub_ne_zero.mpr h) (fun i => by rw [map_sub, equal i i.property, sub_self])
  have limit : (Algebra.norm F[X] (f-g)).natDegree ≤ k :=
    Polynomial.natDegree_le_iff_degree_le.mpr (poleBound_sub W hf hg)
  exact hs.not_ge (by simpa using bound.trans limit)

/-- Finite list of pole-bounded messages at agreement A > k, bounded by
binomial(n, k+1) independently of the base field. -/
theorem elliptic_erasure_list [Fintype I] (P : I → {xy : F × F // W.Equation xy.1 xy.2})
    (distinct : Function.Injective P) (w : I → F) (k A : ℕ) (gap : k < A) :
    ∃ list : Finset W.CoordinateRing,
      list.card ≤ (Fintype.card I).choose (k+1) ∧
      ∀ f, f ∈ list ↔ PoleBound W k f ∧ A ≤ (agree (fun i => pointEval W (P i) f) w).card := by
  classical
  let sets := (Finset.univ : Finset I).powersetCard (k+1)
  let matchOn (s : Finset I) (f : W.CoordinateRing) := PoleBound W k f ∧
    ∀ i ∈ s, pointEval W (P i) f = w i
  let solve (s : Finset I) := if h : ∃ f, matchOn s f then h.choose else 0
  let candidates := sets.image solve
  let qualifies (f : W.CoordinateRing) := PoleBound W k f ∧
    A ≤ (agree (fun i => pointEval W (P i) f) w).card
  refine ⟨candidates.filter qualifies, ?_, ?_⟩
  · calc
      _ ≤ candidates.card := Finset.card_filter_le ..
      _ ≤ sets.card := Finset.card_image_le
      _ = _ := by simp [sets]
  · intro f
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
    obtain ⟨s, hs, size⟩ := Finset.exists_subset_card_eq ((Nat.succ_le_of_lt gap).trans h.2)
    have mf : matchOn s f := ⟨h.1, fun i hi => mem_agree.mp (hs hi)⟩
    have existsMatch : ∃ g, matchOn s g := ⟨f, mf⟩
    have sol : matchOn s (solve s) := by simpa [solve, existsMatch] using existsMatch.choose_spec
    apply Finset.mem_image.mpr
    refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, size⟩, ?_⟩
    exact unique_on_positions W P distinct sol.1 h.1 s (by omega)
      (fun i hi => (sol.2 i hi).trans (mf.2 i hi).symm)

end EllipticCodes
