module

public import EllipticCodes.Patterns
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.Sym.Card

/-! The explicit binomial bound for zero patterns of a polynomial family. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial
open scoped BigOperators

variable {F σ I : Type*} [Field F] [Fintype σ] [Fintype I]

theorem degree_space_bound (D : ℕ) :
    Module.finrank F (restrictTotalDegree σ F D) ≤ (D + Fintype.card σ).choose D := by
  classical
  let indices := {s : σ →₀ ℕ | s.sum (fun _ e => e) ≤ D}
  let encode (s : indices) : Sym (Option σ) D :=
    ⟨s.val.toMultiset.map some + Multiset.replicate (D - s.val.toMultiset.card) none, by
      have hs : s.val.toMultiset.card ≤ D := (Finsupp.card_toMultiset _).trans_le s.property
      simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
      omega⟩
  have hinj : Function.Injective encode := by
    intro a b h
    apply Subtype.ext
    ext i
    have hc := congrArg (fun m : Sym (Option σ) D => m.val.count (some i)) h
    simpa [encode, Multiset.count_map_eq_count' some _ (Option.some_injective σ),
      Multiset.count_replicate] using hc
  calc
    Module.finrank F (restrictTotalDegree σ F D) = Nat.card indices :=
      Module.finrank_eq_nat_card_basis (basisRestrictSupport F indices)
    _ ≤ Nat.card (Sym (Option σ) D) := Nat.card_le_card_of_injective encode hinj
    _ = _ := by
      rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_option]
      congr 1
      omega

omit [Fintype σ] [Fintype I] in
theorem subset_product_degree (G : I → MvPolynomial σ F) (L : ℕ)
    (deg : ∀ i, (G i).totalDegree ≤ L) (s : Finset I) : (∏ i ∈ s, G i).totalDegree ≤ s.card * L := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
    exact (totalDegree_mul ..).trans ((add_le_add (deg i) ih).trans_eq (Nat.add_comm ..))

/-- The nonzero sets are complements of zero sets and have the same count. -/
theorem polynomial_pattern_bound (G : I → MvPolynomial σ F) (L : ℕ)
    (deg : ∀ i, (G i).totalDegree ≤ L) (family : Finset (Finset I))
    (witness : ∀ s ∈ family, ∃ x : σ → F, ∀ i, aeval x (G i) ≠ 0 ↔ i ∈ s) :
    family.card ≤ (Fintype.card I * L + Fintype.card σ).choose (Fintype.card I * L) := by
  classical
  let V := restrictTotalDegree σ F (Fintype.card I * L)
  apply le_trans (card_patterns_le_finrank family G V ?_ ?_) (degree_space_bound _)
  · intro s _
    exact (mem_restrictTotalDegree σ _ _).mpr
      ((subset_product_degree G L deg s).trans (Nat.mul_le_mul_right L (Finset.card_le_univ _)))
  · intro s hs
    obtain ⟨x, hx⟩ := witness s hs
    exact ⟨aeval x, hx⟩

end EllipticCodes
