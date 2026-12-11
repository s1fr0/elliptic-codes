module

public import EllipticCodes.PolynomialPatterns

/-! The independence test used by the deterministic agreement-pattern decoder. -/

@[expose] public section

namespace EllipticCodes.Pruning

variable {F M I E : Type*} [Field F] [AddCommGroup M] [Module F M]
  [AddCommGroup E] [Module F E]

/-- The tail is processed first. A list sorted by increasing cardinality is
therefore scanned in decreasing cardinality by elimination. -/
noncomputable def select (F : Type*) [Field F] [Module F M]
    (p : Finset I → M) (nodes : List (Finset I)) : Finset (Finset I) := by
  classical
  exact nodes.foldr (fun t kept =>
    if p t ∈ Submodule.span F (p '' (kept : Set (Finset I))) then kept else insert t kept) ∅

theorem select_cons (p : Finset I → M) (s : Finset I) (l : List (Finset I)) :
    select F p (s::l) = (by
      classical
      exact if p s ∈ Submodule.span F (p '' (select F p l : Set (Finset I)))
        then select F p l else insert s (select F p l)) := by rfl

theorem select_mem {p : Finset I → M} {t : Finset I} {l : List (Finset I)}
    (ht : t ∈ select F p l) : t ∈ l := by
  classical
  induction l with
  | nil => simp [select] at ht
  | cons s l ih =>
    rw [select_cons] at ht
    split at ht
    · exact List.mem_cons_of_mem _ (ih ht)
    · rcases Finset.mem_insert.mp ht with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem select_independent (p : Finset I → M) (l : List (Finset I)) :
    LinearIndepOn F p (select F p l : Set (Finset I)) := by
  classical
  induction l with
  | nil => simp [select]
  | cons s l ih =>
    rw [select_cons]
    split
    · exact ih
    · rename_i h
      simpa using ih.insert h

theorem select_card [Module.Finite F M] (p : Finset I → M) (l : List (Finset I)) :
    (select F p l).card ≤ Module.finrank F M := by
  simpa using (select_independent (F := F) p l).fintype_card_le_finrank

/-- A functional that is nonzero on s and vanishes on every other candidate
of at least its cardinality certifies that s survives the scan. -/
theorem survives (p : Finset I → M) (ev : M →ₗ[F] E) (s : Finset I) (l : List (Finset I))
    (sorted : l.Pairwise (fun a b => a.card ≤ b.card)) (mem : s ∈ l)
    (nonzero : ev (p s) ≠ 0)
    (zero : ∀ t ∈ l, s.card ≤ t.card → t ≠ s → ev (p t) = 0) :
    s ∈ select F p l := by
  classical
  induction l with
  | nil => simp at mem
  | cons h l ih =>
    obtain ⟨before, tail⟩ := List.pairwise_cons.mp sorted
    rw [select_cons]
    by_cases eq : s = h
    · subst h
      split
      · rename_i dependent
        by_contra missing
        have vanish : Submodule.span F (p '' (select F p l : Set (Finset I))) ≤ LinearMap.ker ev := by
          apply Submodule.span_le.mpr
          rintro _ ⟨t, ht, rfl⟩
          have hl := select_mem ht
          exact zero t (List.mem_cons_of_mem _ hl) (before t hl) (fun e => missing (e ▸ ht))
        exact nonzero (vanish dependent)
      · exact Finset.mem_insert_self ..
    · have ht := ih tail (List.mem_cons.mp mem |>.resolve_left eq)
        (fun t hl => zero t (List.mem_cons_of_mem _ hl))
      split
      · exact ht
      · exact Finset.mem_insert_of_mem ht

noncomputable def children (i : I) (previous : Finset (Finset I)) : List (Finset I) := by
  classical
  exact (previous.toList ++ previous.toList.map (insert i)).mergeSort
    (fun a b => decide (a.card ≤ b.card))

theorem mem_children {i : I} {nodes : Finset (Finset I)} {s : Finset I} [d : DecidableEq I] :
    s ∈ children i nodes ↔ s ∈ nodes ∨ ∃ t ∈ nodes, insert i t = s := by
  have hd : d = Classical.decEq I := Subsingleton.elim _ _
  subst d
  simp [children]

theorem children_sorted (i : I) (nodes : Finset (Finset I)) :
    (children i nodes).Pairwise (fun a b => a.card ≤ b.card) := by
  classical
  unfold children
  simpa using (List.pairwise_mergeSort (le := fun a b : Finset I => decide (a.card ≤ b.card))
    (by simp; exact fun _ _ _ => le_trans) (by simpa using fun a b : Finset I => le_total a.card b.card)
    (nodes.toList ++ nodes.toList.map (insert i)))

noncomputable def enumerate (F : Type*) [Field F] [Module F M] (p : Finset I → M) :
    List I → Finset (Finset I)
  | [] => {∅}
  | i::l => select F p (children i (enumerate F p l))

theorem within_prefix [DecidableEq I] (p : Finset I → M) (l : List I) {s : Finset I}
    (hs : s ∈ enumerate F p l) : s ⊆ l.toFinset := by
  classical
  induction l generalizing s with
  | nil =>
    simp [enumerate] at hs
    simp [hs]
  | cons i l ih =>
    change s ∈ select F p _ at hs
    rcases mem_children.mp (select_mem hs) with h | ⟨t, ht, rfl⟩
    · exact (ih h).trans (by simp)
    · simpa using Finset.insert_subset_insert i (ih ht)

/-- Over any extension field, an evaluation with the indicated product
nonvanishing rule retains the exact nonzero set through all prefix steps. -/
theorem enumerate_complete [DecidableEq I] (p : Finset I → M) (ev : M →ₗ[F] E)
    (good : I → Prop) [DecidablePred good]
    (test : ∀ s, ev (p s) ≠ 0 ↔ ∀ i ∈ s, good i) (l : List I) :
    l.toFinset.filter good ∈ enumerate F p l := by
  classical
  induction l with
  | nil => simp [enumerate]
  | cons i l ih =>
    let s := (i::l).toFinset.filter good
    let ns := children i (enumerate F p l)
    change s ∈ select F p ns
    apply survives p ev s ns (children_sorted ..)
    · apply mem_children.mpr
      by_cases h : good i
      · exact Or.inr ⟨_, ih, by simp [s, Finset.filter_insert, h]⟩
      · exact Or.inl (by simpa [s, Finset.filter_insert, h] using ih)
    · exact (test s).2 fun _ h => (Finset.mem_filter.mp h).2
    · intro t ht hcard hne
      by_contra hn
      have inside : t ⊆ (i::l).toFinset := by
        rcases mem_children.mp ht with h | ⟨a, ha, rfl⟩
        · exact (within_prefix p l h).trans (by simp)
        · simpa using Finset.insert_subset_insert i (within_prefix p l ha)
      exact hne (Finset.eq_of_subset_of_card_le (fun j hj => Finset.mem_filter.mpr
        ⟨inside hj, (test t).1 hn j hj⟩) hcard)

end EllipticCodes.Pruning
