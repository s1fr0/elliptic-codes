module

public import EllipticCodes.AffineCapacity

/-! Uniform polynomial list-size and exact-support correlated-agreement bounds
for full one-point elliptic curve codes (Theorem 1.1). -/

@[expose] public section

namespace EllipticCodes

universe u v

/-- At any fixed positive gap δ from the rate, full one-point elliptic codes have
polynomial list size and polynomially many exceptional affine challenges; outside
that exceptional set, two messages in L(kO) witness exact-support agreement. -/
theorem elliptic_capacity {δ : ℝ} (positive : 0 < δ) (bounded : δ < 1) :
    ∃ c : ℕ, ∀ (F : Type u) (I : Type v) [Field F] [Fintype F] [Fintype I]
      (a b : F) (k A p : ℕ) [CharP F p], 0 < k → k < Fintype.card I → max 3 k < p →
      (k : ℝ)+δ*Fintype.card I ≤ A → A ≤ Fintype.card I →
      ∀ (P : I → {xy : F × F // (shortModel a b).Equation xy.1 xy.2}),
        Function.Injective P → (∀ i, (shortModel a b).Nonsingular (P i).val.1 (P i).val.2) →
        (∀ w : I → F, ∃ l : Finset (shortModel a b).CoordinateRing,
          l.card ≤ (Fintype.card I)^c ∧ ∀ f, f ∈ l ↔ PoleBound (shortModel a b) k f ∧
            A ≤ (agree (fun i => pointEval (shortModel a b) (P i) f) w).card) ∧
        (∀ u v : I → F, ∃ T : Finset F, T.card ≤ (Fintype.card I)^c ∧
          ∀ z ∉ T, ∀ f : (shortModel a b).CoordinateRing, PoleBound (shortModel a b) k f →
            A ≤ (agree (fun i => pointEval (shortModel a b) (P i) f) (line u v z)).card →
            ∃ f₀ f₁ : (shortModel a b).CoordinateRing,
              PoleBound (shortModel a b) k f₀ ∧ PoleBound (shortModel a b) k f₁ ∧
              f = f₀ + z • f₁ ∧ ∀ i,
                (pointEval (shortModel a b) (P i) f = line u v z i ↔
                  pointEval (shortModel a b) (P i) f₀ = u i ∧
                  pointEval (shortModel a b) (P i) f₁ = v i)) := by
  obtain ⟨s,lists⟩ := elliptic_capacity_list.{u,v} positive bounded
  obtain ⟨t,lines⟩ := elliptic_capacity_mca.{u,v} positive bounded
  refine ⟨max s t,?_⟩
  intro F I _ _ _ a b k A p _ hk hn hp gap length P distinct smooth
  have npos := hk.trans hn
  constructor
  · intro w
    obtain ⟨l,card,spec⟩ := lists F I a b k A p hk hn hp gap length P distinct smooth w
    exact ⟨l,card.trans (Nat.pow_le_pow_right npos (le_max_left ..)),spec⟩
  · intro u v
    obtain ⟨T,card,lifts⟩ := lines F I a b k A p hk hn hp gap length P distinct smooth u v
    refine ⟨T, card.trans (Nat.pow_le_pow_right npos (le_max_right ..)), ?_⟩
    intro z outside f pole score
    let W := shortModel a b
    obtain ⟨m, rfl⟩ := (messageFunction_range W k f).mpr pole
    obtain ⟨m₀, m₁, combine, support⟩ := lifts z outside m score
    refine ⟨messageFunction W k m₀, messageFunction W k m₁,
      (messageFunction_range W k _).mp ⟨m₀, rfl⟩,
      (messageFunction_range W k _).mp ⟨m₁, rfl⟩, ?_, support⟩
    rw [combine, map_add, map_smul]

end EllipticCodes
