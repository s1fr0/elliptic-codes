module

public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A discrete form of the simplex count in Section 3. Compositions supply
the unweighted simplex, including its slack coordinate. Division with
remainder compares it to the weighted jet lattice. -/

@[expose] public section

namespace EllipticCodes.Lattice

open Finset

abbrev Composition (h W : ℕ) := {x : Fin (h+1) → ℕ // ∑ i, x i = W}

noncomputable instance (h W : ℕ) : Fintype (Composition h W) :=
  Fintype.ofEquiv _ (Sym.equivNatSumOfFintype (Fin (h+1)) W)

theorem composition_count (h W : ℕ) : Fintype.card (Composition h W) = (W+h).choose h := by
  rw [Fintype.card_congr (Sym.equivNatSumOfFintype _ W).symm, Sym.card_sym_eq_choose,
    Fintype.card_fin, show h+1+W-1 = W+h by omega, Nat.choose_symm_add]

private def permute {h W : ℕ} (e : Equiv.Perm (Fin (h+1))) : Composition h W ≃ Composition h W where
  toFun x := ⟨x.val ∘ e, (Equiv.sum_comp e x.val).trans x.property⟩
  invFun x := ⟨x.val ∘ e.symm, (Equiv.sum_comp e.symm x.val).trans x.property⟩
  left_inv x := by apply Subtype.ext; funext i; simp
  right_inv x := by apply Subtype.ext; funext i; simp

theorem coordinate_sum (h W : ℕ) (i : Fin (h+1)) :
    (h+1)*(∑ x : Composition h W, x.val i) = Fintype.card (Composition h W)*W := by
  classical
  have same (j : Fin (h+1)) : (∑ x : Composition h W, x.val i) = ∑ x : Composition h W, x.val j := by
    let swap := permute (W := W) (Equiv.swap i j)
    calc
      _ = ∑ x : Composition h W, (swap x).val i := (swap.sum_comp _).symm
      _ = _ := by simp [swap, permute]
  calc
    _ = ∑ _ : Fin (h+1), ∑ x : Composition h W, x.val i := by simp
    _ = ∑ j : Fin (h+1), ∑ x : Composition h W, x.val j := sum_congr rfl (fun j _ => same j)
    _ = ∑ x : Composition h W, ∑ j, x.val j := sum_comm
    _ = _ := by simp_rw [fun x : Composition h W => x.property]; simp

def weight {h : ℕ} (c : Fin h → ℕ) : ℕ := ∑ i, (i.val+1)*c i

abbrev Weighted (h W : ℕ) := {c : Fin h → ℕ // weight c ≤ W}

noncomputable instance (h W : ℕ) : Fintype (Weighted h W) := by
  classical
  have bounded (c : Weighted h W) (i : Fin h) : c.val i ≤ W := by
    calc
      _ ≤ (i.val+1)*c.val i := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ weight c.val := single_le_sum (f := fun j : Fin h => (j.val+1)*c.val j)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      _ ≤ W := c.property
  let pack (c : Weighted h W) (i : Fin h) : Fin (W+1) := ⟨c.val i, Nat.lt_succ_of_le (bounded c i)⟩
  let : Finite (Weighted h W) := Finite.of_injective pack fun a b eq =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun eq i))
  exact Fintype.ofFinite _

abbrev Remainders (h : ℕ) := (i : Fin h) → Fin (i.val+1)

def rounded {h W : ℕ} (x : Composition h W) : Weighted h W :=
  ⟨fun i => x.val i.succ / (i.val+1), by
    calc
      _ ≤ ∑ i : Fin h, x.val i.succ := sum_le_sum fun i _ => Nat.mul_div_le _ _
      _ ≤ W := by have hw := x.property; rw [Fin.sum_univ_succ] at hw; omega⟩

def residue {h W : ℕ} (x : Composition h W) : Remainders h :=
  fun i => ⟨x.val i.succ % (i.val+1), Nat.mod_lt _ (by omega)⟩

noncomputable def goodCompositions (h W S : ℕ) : Finset (Composition h W) :=
  univ.filter (fun x => ∑ i, (rounded x).val i ≤ S)

noncomputable def goodWeighted (h W S : ℕ) : Finset (Weighted h W) :=
  univ.filter (fun x => ∑ i, x.val i ≤ S)

theorem lower_sandwich (h W S : ℕ) :
    (goodCompositions h W S).card ≤ (goodWeighted h W S).card * Fintype.card (Remainders h) := by
  classical
  let pack (x : goodCompositions h W S) : (goodWeighted h W S) × Remainders h :=
    (⟨rounded x.val, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp x.property).2⟩⟩, residue x.val)
  have inj : Function.Injective pack := by
    intro a b eq
    have coef (i : Fin h) : a.val.val i.succ = b.val.val i.succ := by
      have q := congrArg (fun t : (goodWeighted h W S) × Remainders h => t.1.val.val i) eq
      have r := congrArg (fun t : (goodWeighted h W S) × Remainders h => (t.2 i).val) eq
      change a.val.val i.succ / (i.val+1) = b.val.val i.succ / (i.val+1) at q
      change a.val.val i.succ % (i.val+1) = b.val.val i.succ % (i.val+1) at r
      exact (Nat.mod_add_div _ _).symm.trans ((congrArg₂ (·+·) r
        (congrArg (fun v => (i.val+1)*v) q)).trans (Nat.mod_add_div _ _))
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ coef i
    have ha := a.val.property
    have hb := b.val.property
    rw [Fin.sum_univ_succ] at ha hb
    simp_rw [coef] at ha
    omega
  simpa using Fintype.card_le_of_injective pack inj

def enlarged (h W : ℕ) := W + ∑ i : Fin h, i.val

private def inflate {h W : ℕ} (a : Weighted h W × Remainders h) : Composition h (enlarged h W) :=
  let v (i : Fin h) := (i.val+1)*a.1.val i + (a.2 i).val
  let n := enlarged h W
  have bound : ∑ i, v i ≤ n := by
    have hr : ∑ i, (a.2 i).val ≤ ∑ i : Fin h, i.val :=
      sum_le_sum fun i _ => Nat.le_of_lt_succ (a.2 i).isLt
    simpa only [v, sum_add_distrib, n, enlarged, weight] using Nat.add_le_add a.1.property hr
  ⟨Fin.cases (n - ∑ i, v i) v, by rw [Fin.sum_univ_succ]; simpa using Nat.sub_add_cancel bound⟩

theorem upper_sandwich (h W : ℕ) : Fintype.card (Weighted h W) * Fintype.card (Remainders h)
    ≤ (enlarged h W + h).choose h := by
  have inj : Function.Injective (inflate (h := h) (W := W)) := by
    intro a b he
    have high (i : Fin h) :
        (i.val+1)*a.1.val i + (a.2 i).val = (i.val+1)*b.1.val i + (b.2 i).val :=
      congrArg (fun x : Composition h (enlarged h W) => x.val i.succ) he
    apply Prod.ext
    · apply Subtype.ext
      funext i
      have h := congrArg (fun x => x / (i.val+1)) (high i)
      simpa [Nat.mul_add_div, Nat.div_eq_of_lt (a.2 i).isLt, Nat.div_eq_of_lt (b.2 i).isLt] using h
    · funext i
      apply Fin.ext
      have h := congrArg (fun x => x % (i.val+1)) (high i)
      simpa [Nat.mod_eq_of_lt (a.2 i).isLt, Nat.mod_eq_of_lt (b.2 i).isLt] using h
  simpa [composition_count] using Fintype.card_le_of_injective _ inj

end EllipticCodes.Lattice
