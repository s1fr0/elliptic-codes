module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact agreement on a received affine line, as in Section 5. -/

namespace EllipticCodes

variable {F I : Type*} [Fintype I]

noncomputable def agree (f w : I → F) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => f i = w i)

@[simp] theorem mem_agree {f w : I → F} {i : I} :
    i ∈ agree f w ↔ f i = w i := by classical simp [agree]

variable [Field F]

def line (u v : I → F) (z : F) : I → F := fun i => u i + z * v i

/-- Witnesses decompose the particular candidate and preserve its entire support. -/
def Lifts (C : Submodule F (I → F)) (u v : I → F) (z : F) (f : I → F) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, f = a + z • b ∧
    ∀ i, i ∈ agree f (line u v z) ↔ a i = u i ∧ b i = v i

/-- A second challenge consistent on the original support supplies witnesses. -/
theorem lifts_of_second_challenge {C : Submodule F (I → F)} {u v f g : I → F}
    {z t : F} (hz : t ≠ z) (hf : f ∈ C) (hg : g ∈ C)
    (hs : agree f (line u v z) ⊆ agree g (line u v t)) :
    Lifts C u v z f := by
  let b := (t-z)⁻¹ • (g-f)
  let a := f-z • b
  have hb : b ∈ C := C.smul_mem _ (C.sub_mem hg hf)
  refine ⟨a, C.sub_mem hf (C.smul_mem _ hb), b, hb, ?_, ?_⟩
  · exact (sub_add_cancel f (z • b)).symm
  · intro i
    change i ∈ agree f (line u v z) ↔ f i - z * b i = u i ∧ b i = v i
    constructor
    · intro hi
      have hfi := mem_agree.mp hi
      have hgi := mem_agree.mp (hs hi)
      have hbi : b i = v i := by
        change (t-z)⁻¹ * (g i - f i) = v i
        rw [hgi, hfi]
        unfold line
        field_simp [sub_ne_zero.mpr hz]
        ring
      refine ⟨?_, hbi⟩
      rw [hfi, hbi]
      exact add_sub_cancel_right _ _
    · rintro ⟨ha, hb'⟩
      apply mem_agree.mpr
      change f i = u i + z * v i
      rw [← ha, ← hb', sub_add_cancel]

def Bad (C : Submodule F (I → F)) (u v : I → F) (A : ℕ) (z : F) : Prop :=
  ∃ f ∈ C, A ≤ (agree f (line u v z)).card ∧ ¬ Lifts C u v z f

/-- If a family contains every qualifying exact support across the line,
at most its cardinality many challenges can violate exact-support lifting. -/
theorem exists_exception_set [Fintype F] (C : Submodule F (I → F))
    (u v : I → F) (A : ℕ) (patterns : Finset (Finset I))
    (covers : ∀ z f, f ∈ C → A ≤ (agree f (line u v z)).card →
      agree f (line u v z) ∈ patterns) :
    ∃ T : Finset F, T.card ≤ patterns.card ∧
      ∀ z ∉ T, ∀ f ∈ C, A ≤ (agree f (line u v z)).card → Lifts C u v z f := by
  classical
  let T := Finset.univ.filter (Bad C u v A)
  have bad (z : F) (hz : z ∈ T) : Bad C u v A z := (Finset.mem_filter.mp hz).2
  let word (z : F) := if h : z ∈ T then (bad z h).choose else 0
  have selected (z : F) (hz : z ∈ T) :
      word z ∈ C ∧ A ≤ (agree (word z) (line u v z)).card ∧
      ¬ Lifts C u v z (word z) := by
    simpa [word, hz] using (bad z hz).choose_spec
  refine ⟨T, ?_, ?_⟩
  · apply Finset.card_le_card_of_injOn (fun z => agree (word z) (line u v z))
    · intro z hz
      exact covers z (word z) (selected z hz).1 (selected z hz).2.1
    · intro z hz t ht heq
      by_contra h
      exact (selected z hz).2.2
        (lifts_of_second_challenge (Ne.symm h) (selected z hz).1
          (selected t ht).1 (le_of_eq heq))
  · intro z hz f hf hA
    by_contra h
    exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hA, h⟩)

end EllipticCodes
