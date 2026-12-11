module

public import EllipticCodes.ExactSupport
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! Exact list filtering from a pattern cover and erasure-uniqueness list bounds. -/

namespace EllipticCodes

variable {F I : Type*} [Fintype I]

def computedAgree [DecidableEq F] (f w : I → F) : Finset I :=
  Finset.univ.filter (fun i => f i = w i)

theorem computedAgree_eq [DecidableEq F] (f w : I → F) : computedAgree f w = agree f w := by
  ext i
  simp [computedAgree]

/-- Filter candidate codewords recovered by an erasure solver on each enumerated
pattern to those meeting the agreement threshold A. -/
def decodedList [DecidableEq F] (w : I → F) (A : ℕ)
    (patterns : Finset (Finset I)) (solve : Finset I → Option (I → F)) :
    Finset (I → F) := (patterns.biUnion (fun s => (solve s).toList.toFinset)).filter
    (fun f => A ≤ (computedAgree f w).card)

/-- Exactness holds even when the enumeration contains unrealizable patterns. -/
theorem decodedList_exact [DecidableEq F] (C : Set (I → F)) (w : I → F)
    (A : ℕ) (patterns : Finset (Finset I)) (solve : Finset I → Option (I → F))
    (sound : ∀ s ∈ patterns, ∀ f, solve s = some f → f ∈ C)
    (covers : ∀ f ∈ C, A ≤ (agree f w).card → ∃ s ∈ patterns, solve s = some f)
    (f : I → F) :
    f ∈ decodedList w A patterns solve ↔ f ∈ C ∧ A ≤ (agree f w).card := by
  classical
  have entry (s : Finset I) : f ∈ (solve s).toList.toFinset ↔ solve s = some f := by
    cases h : solve s <;> simp [eq_comm]
  simp only [decodedList, Finset.mem_filter, Finset.mem_biUnion, entry]
  rw [computedAgree_eq]
  constructor
  · rintro ⟨⟨s, hs, h⟩, ha⟩
    exact ⟨sound s hs f h, ha⟩
  · rintro ⟨hf, ha⟩
    exact ⟨covers f hf ha, ha⟩

/-- Small-dimension regime: any code uniquely determined on every r-coordinate
subset has at most binomial(n,r) close codewords, independent of the field size. -/
theorem list_card_le_choose (C : Set (I → F)) (w : I → F) (r A : ℕ) (hr : r ≤ A)
    (uniqueOn : ∀ (s : Finset I), s.card = r → ∀ f ∈ C, ∀ g ∈ C,
      (∀ i ∈ s, f i = g i) → f = g)
    (L : Finset (I → F)) (qualifies : ∀ f ∈ L, f ∈ C ∧ A ≤ (agree f w).card) :
    L.card ≤ (Fintype.card I).choose r := by
  classical
  have existsKey (f : I → F) (h : f ∈ L) :
      ∃ s ⊆ agree f w, s.card = r :=
    Finset.exists_subset_card_eq (hr.trans (qualifies f h).2)
  let key (f : I → F) := if hf : f ∈ L then (existsKey f hf).choose else ∅
  have spec (f : I → F) (hf : f ∈ L) : key f ⊆ agree f w ∧ (key f).card = r := by
    simpa [key, hf] using (existsKey f hf).choose_spec
  calc
    L.card ≤ (Finset.univ.powersetCard r : Finset (Finset I)).card := by
      apply Finset.card_le_card_of_injOn key
      · intro f hf
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (spec f hf).2⟩
      · intro f hf g hg h
        apply uniqueOn (key f) (spec f hf).2 f (qualifies f hf).1 g (qualifies g hg).1
        intro i hi
        exact (mem_agree.mp ((spec f hf).1 hi)).trans
          (mem_agree.mp ((spec g hg).1 (h ▸ hi))).symm
    _ = (Fintype.card I).choose r := by simp

end EllipticCodes
