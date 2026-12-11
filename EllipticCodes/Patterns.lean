module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! Triangular evaluation proof of the zero-pattern estimate in Section 4.
The ambient algebra can already be a quotient by the interpolation equation. -/

namespace EllipticCodes

open scoped BigOperators

variable {F R I : Type*} [Field F] [CommRing R] [Algebra F R]

/-- Record the indices with nonzero evaluation. Complementation gives
the agreement patterns used in the paper. Each realized pattern supplies
one independent product in any vector space containing these products. -/
theorem card_patterns_le_finrank (family : Finset (Finset I)) (residual : I → R)
    (V : Submodule F R) [Module.Finite F V]
    (contained : ∀ s ∈ family, (∏ i ∈ s, residual i) ∈ V)
    (realized : ∀ s ∈ family, ∃ e : R →ₐ[F] F, ∀ i, e (residual i) ≠ 0 ↔ i ∈ s) :
    family.card ≤ Module.finrank F V := by
  classical
  let v (s : family) : V := ⟨∏ i ∈ s.val, residual i, contained _ s.property⟩
  have free : LinearIndependent F v := by
    refine linearIndependent_iff'.mpr fun terms coeff relation i hi => ?_
    by_contra hn
    let active := terms.filter (fun t => coeff t ≠ 0)
    have ha : active.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
    obtain ⟨s, hs, least⟩ := Finset.exists_min_image active (fun t => t.val.card) ha
    obtain ⟨e, he⟩ := realized _ s.property
    let ev : V →ₗ[F] F := e.toLinearMap.comp V.subtype
    have criterion (t : family) : ev (v t) ≠ 0 ↔ t.val ⊆ s.val := by
      change e (∏ i ∈ t.val, residual i) ≠ 0 ↔ _
      simp only [map_prod, Finset.prod_ne_zero_iff, he]
      rfl
    have off (t : family) (ht : t ∈ terms) (hne : t ≠ s) :
        coeff t • ev (v t) = 0 := by
      by_cases h : coeff t = 0
      · simp [h]
      have hzero : ev (v t) = 0 := by
        by_contra h'
        exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le ((criterion t).mp h')
          (least _ (Finset.mem_filter.mpr ⟨ht, h⟩))))
      simp [hzero]
    have ht := (Finset.mem_filter.mp hs).1
    have hr := congrArg ev relation
    rw [map_sum, map_zero] at hr
    simp only [map_smul] at hr
    rw [Finset.sum_eq_single s off (fun h => (h ht).elim)] at hr
    exact (smul_ne_zero (Finset.mem_filter.mp hs).2 ((criterion s).2 (le_refl _))) hr
  simpa using free.fintype_card_le_finrank

end EllipticCodes
