module

public import EllipticCodes.Decoding
public import EllipticCodes.PolynomialPatterns

/-! The list and MCA reductions for a family of polynomial descriptions
over an extension field. The coordinate index and the base field are shared;
the parameter field and the scalar-challenge field may differ. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial

variable {F K I σ α : Type*} [Field F] [Field K] [Fintype I] [Fintype σ] [Fintype α]

def Realizes (G : I → MvPolynomial σ K) (s : Finset I) : Prop :=
  ∃ x : σ → K, ∀ i, aeval x (G i) = 0 ↔ i ∈ s

noncomputable def chartSupports (G : I → MvPolynomial σ K) : Finset (Finset I) := by
  classical exact Finset.univ.filter (Realizes G)

theorem card_chartSupports (G : I → MvPolynomial σ K) (L : ℕ)
    (deg : ∀ i, (G i).totalDegree ≤ L) :
    (chartSupports G).card ≤ (Fintype.card I * L + Fintype.card σ).choose (Fintype.card I * L) := by
  classical
  let family := (chartSupports G).image (fun s => sᶜ)
  have eqcard : family.card = (chartSupports G).card :=
    Finset.card_image_of_injective _ compl_injective
  rw [← eqcard]
  apply polynomial_pattern_bound G L deg
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hs).2
  exact ⟨x, fun i => (not_congr (hx i)).trans Finset.mem_compl.symm⟩

noncomputable def allSupports (G : α → I → MvPolynomial σ K) : Finset (Finset I) := by
  classical exact Finset.univ.biUnion (fun a => chartSupports (G a))

omit [Fintype σ] in
theorem mem_allSupports {G : α → I → MvPolynomial σ K} {s : Finset I}
    (described : ∃ a, Realizes (G a) s) : s ∈ allSupports G := by
  classical
  obtain ⟨a, ha⟩ := described
  exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩

theorem card_allSupports (G : α → I → MvPolynomial σ K) (L : ℕ)
    (deg : ∀ a i, (G a i).totalDegree ≤ L) : (allSupports G).card ≤
    Fintype.card α * (Fintype.card I * L + Fintype.card σ).choose (Fintype.card I * L) := by
  classical
  calc
    (allSupports G).card ≤ ∑ a, (chartSupports (G a)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : α, (Fintype.card I * L + Fintype.card σ).choose (Fintype.card I * L) :=
      Finset.sum_le_sum fun a _ => card_chartSupports (G a) L (deg a)
    _ = _ := by simp

omit [Field F] in
/-- The scalar list conclusion from uniqueness on A positions and the chart construction. -/
theorem list_bound_of_charts (C : Set (I → F)) (w : I → F) (A L : ℕ)
    (G : α → I → MvPolynomial σ K) (deg : ∀ a i, (G a i).totalDegree ≤ L)
    (uniqueOn : ∀ f ∈ C, ∀ g ∈ C, ∀ (s : Finset I), A ≤ s.card →
      (∀ i ∈ s, f i = g i) → f = g)
    (describes : ∀ f ∈ C, A ≤ (agree f w).card → ∃ a, Realizes (G a) (agree f w))
    (list : Finset (I → F)) (qualifies : ∀ f ∈ list, f ∈ C ∧ A ≤ (agree f w).card) :
    list.card ≤ Fintype.card α * (Fintype.card I * L + Fintype.card σ).choose (Fintype.card I * L) := by
  apply le_trans (Finset.card_le_card_of_injOn (fun f => agree f w) ?_ ?_) (card_allSupports G L deg)
  · intro f hf
    exact mem_allSupports (describes f (qualifies f hf).1 (qualifies f hf).2)
  · intro f hf g hg h
    apply uniqueOn f (qualifies f hf).1 g (qualifies g hg).1 (agree f w) (qualifies f hf).2
    change agree f w = agree g w at h
    intro i hi
    exact (mem_agree.mp hi).trans (mem_agree.mp (h ▸ hi)).symm

/-- The exact-support part of Theorem 1.1 from its polynomial charts. -/
theorem affine_bound_of_charts [Fintype F] (C : Submodule F (I → F)) (u v : I → F)
    (A L : ℕ) (G : α → I → MvPolynomial σ K) (deg : ∀ a i, (G a i).totalDegree ≤ L)
    (describes : ∀ z f, f ∈ C → A ≤ (agree f (line u v z)).card →
      ∃ a, Realizes (G a) (agree f (line u v z))) :
    ∃ T : Finset F,
      T.card ≤ Fintype.card α * (Fintype.card I * L + Fintype.card σ).choose (Fintype.card I * L) ∧
      ∀ z ∉ T, ∀ f ∈ C, A ≤ (agree f (line u v z)).card → Lifts C u v z f := by
  obtain ⟨T, hT, good⟩ := exists_exception_set C u v A (allSupports G)
    (fun z f hf hA => mem_allSupports (describes z f hf hA))
  exact ⟨T, hT.trans (card_allSupports G L deg), good⟩

end EllipticCodes
