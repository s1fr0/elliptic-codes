module

public import EllipticCodes.Pruning

/-! The polynomial specialization of the prefix decoder with its list bound. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial

variable {F K I σ : Type*} [Field F] [Field K] [Algebra F K] [Fintype I] [Fintype σ]

/-- Coefficient vector for one squarefree prefix product in the common degree space. -/
noncomputable def prefixVector (G : I → MvPolynomial σ F) (L : ℕ)
    (deg : ∀ i, (G i).totalDegree ≤ L) (s : Finset I) :
    restrictTotalDegree σ F (Fintype.card I * L) := by
  classical
  refine ⟨∏ i ∈ s, G i, (mem_restrictTotalDegree _ _ _).mpr ?_⟩
  exact (subset_product_degree G L deg s).trans (Nat.mul_le_mul_right L (Finset.card_le_univ _))

omit [Fintype σ] in
/-- A single base-field cover contains the nonzero pattern for every
parameter point over every extension field. -/
theorem cover_contains_pattern [DecidableEq I] (G : I → MvPolynomial σ F) (L : ℕ)
    (deg : ∀ i, (G i).totalDegree ≤ L) (order : List I) (x : σ → K)
    [DecidablePred (fun i => aeval x (G i) ≠ 0)] :
    order.toFinset.filter (fun i => aeval x (G i) ≠ 0) ∈
      Pruning.enumerate F (prefixVector G L deg) order := by
  let ev := (aeval x : MvPolynomial σ F →ₐ[F] K).toLinearMap.comp
    (restrictTotalDegree σ F (Fintype.card I * L)).subtype
  apply Pruning.enumerate_complete (prefixVector G L deg) ev
  intro s
  change (aeval x : MvPolynomial σ F →ₐ[F] K) (∏ i ∈ s, G i) ≠ 0 ↔ _
  simp only [map_prod, Finset.prod_ne_zero_iff]

theorem cover_size (G : I → MvPolynomial σ F) (L : ℕ)
    (deg : ∀ i, (G i).totalDegree ≤ L) (order : List I) :
    (Pruning.enumerate F (prefixVector G L deg) order).card ≤
      (Fintype.card I * L + Fintype.card σ).choose (Fintype.card I * L) := by
  cases order with
  | nil =>
    simp only [Pruning.enumerate, Finset.card_singleton]
    exact Nat.choose_pos (Nat.le_add_right _ _)
  | cons i l =>
    exact (Pruning.select_card (F := F) _ _).trans (degree_space_bound _)

end EllipticCodes
