module

public import EllipticCodes.Lattice
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! First-moment and shell bounds for the interpolation lattice. -/

@[expose] public section

namespace EllipticCodes.Lattice

open Finset

theorem rounded_moment (h W : ℕ) :
    (∑ x : Composition h W, ∑ i, ((rounded x).val i : ℝ)) ≤
      Fintype.card (Composition h W) * (W : ℝ) / (h+1) * (harmonic h : ℝ) := by
  classical
  have count (i : Fin (h+1)) :
      (∑ x : Composition h W, (x.val i : ℝ)) =
        Fintype.card (Composition h W) * (W : ℝ) / (h+1) := by
    apply (eq_div_iff (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast coordinate_sum h W i
  have harm : (∑ i : Fin h, ((i.val+1 : ℝ)⁻¹)) = (harmonic h : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ((j : ℝ)+1)⁻¹) h]
    simp [harmonic]
  rw [sum_comm]
  calc
    _ ≤ ∑ i : Fin h, ∑ x : Composition h W, (x.val i.succ : ℝ)/(i.val+1) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro x _
      apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast Nat.div_mul_le_self (x.val i.succ) (i.val+1)
    _ = _ := by
      simp_rw [← Finset.sum_div, count, div_eq_mul_inv]
      rw [← Finset.mul_sum, harm]

theorem good_fraction {h W S : ℕ} {θ m : ℝ} (pos : 0 < m)
    (cutoff : (1 + 3*θ/4)*m ≤ (S : ℝ)+1)
    (mean : (W : ℝ) / (h+1) * (harmonic h : ℝ) ≤ (1+θ/2)*m) :
    θ * Fintype.card (Composition h W) ≤ (4+3*θ)*(goodCompositions h W S).card := by
  classical
  let good := goodCompositions h W S
  let bad := (univ : Finset (Composition h W)) \ good
  let cost (x : Composition h W) : ℝ := ∑ i, ((rounded x).val i : ℝ)
  have fail (x : Composition h W) (hx : x ∈ bad) : (1+3*θ/4)*m ≤ cost x := by
    have outside := (mem_sdiff.mp hx).2
    have larger : S < ∑ i, (rounded x).val i := by
      simpa [good, goodCompositions] using outside
    apply cutoff.trans
    dsimp [cost]
    exact_mod_cast (show S+1 ≤ ∑ i, (rounded x).val i from larger)
  have hcard : (bad.card : ℝ) = Fintype.card (Composition h W) - (good.card : ℝ) := by
    rw [show bad = univ \ good by rfl, card_sdiff_of_subset (subset_univ _), card_univ, Nat.cast_sub good.card_le_univ]
  have key : (bad.card : ℝ)*((1+3*θ/4)*m) ≤
      Fintype.card (Composition h W) * ((1+θ/2)*m) := by
    calc
      _ = ∑ _ ∈ bad, (1+3*θ/4)*m := by simp
      _ ≤ ∑ x ∈ bad, cost x := sum_le_sum fail
      _ ≤ ∑ x, cost x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by
        dsimp [cost]; positivity)
      _ ≤ _ := (rounded_moment h W).trans (by
        convert mul_le_mul_of_nonneg_left mean (Nat.cast_nonneg (Fintype.card (Composition h W))) using 1
        ring)
  rw [hcard] at key
  apply le_of_mul_le_mul_right (a := m) _ pos
  change θ * (Fintype.card (Composition h W) : ℝ) * m ≤ (4+3*θ)*(good.card : ℝ)*m
  linarith only [key]

theorem choose_shell (W b h : ℕ) :
    (W+b+h).choose h * W^h ≤ (W+h).choose h * (W+b)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    apply Nat.le_of_mul_le_mul_right (c := h+1) _ (by omega)
    have c₁ := Nat.add_one_mul_choose_eq (W+b+h) h
    have c₂ := Nat.add_one_mul_choose_eq (W+h) h
    have step : (W+b+h+1)*W ≤ (W+h+1)*(W+b) := by nlinarith
    calc
      _ = ((W+b+h+1).choose (h+1) * (h+1)) * (W^h * W) := by rw [pow_succ, show W+b+(h+1) = W+b+h+1 by omega]; ring
      _ = ((W+b+h).choose h * W^h) * ((W+b+h+1)*W) := by rw [← c₁]; ring
      _ ≤ ((W+h).choose h*(W+b)^h)*((W+h+1)*(W+b)) := Nat.mul_le_mul ih step
      _ = (W+(h+1)).choose (h+1)*(W+b)^(h+1)*(h+1) := by
        rw [pow_succ, show W+(h+1) = W+h+1 by omega]
        nlinarith only [congrArg (fun v => v * (W+b)^h * (W+b)) c₂]

/-- The dimension loss in the weighted lattice follows entirely from finite
counts, with the growth factor from enlarging the simplex made explicit. -/
theorem shell_exponential {h W S b : ℕ} {θ m : ℝ} (pos : 0 < m) (hW : 0 < W) (hθ : 0 < θ)
    (cutoff : (1+3*θ/4)*m ≤ (S : ℝ)+1)
    (mean : (W : ℝ)/(h+1)*(harmonic h : ℝ) ≤ (1+θ/2)*m) :
    θ * Fintype.card (Weighted h (W+b)) ≤ (4+3*θ) * (goodWeighted h W S).card *
      Real.exp ((enlarged h b : ℝ) / W * h) := by
  classical
  let r : ℝ := Fintype.card (Remainders h)
  have hr : 0 < r := by
    let : Nonempty (Remainders h) := ⟨fun _ => 0⟩
    dsimp [r]
    exact_mod_cast Fintype.card_pos (α := Remainders h)
  let C : ℝ := Fintype.card (Composition h W)
  have key : θ*C ≤ (4+3*θ)*((goodWeighted h W S).card * r) := by
    apply (good_fraction pos cutoff mean).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp [r]
    exact_mod_cast lower_sandwich h W S
  let X := enlarged h b
  have upper : Fintype.card (Weighted h (W+b)) * r ≤ ((W+X+h).choose h : ℝ) := by
    have eq : enlarged h (W+b) = W+X := by simp [enlarged, X, Nat.add_assoc]
    dsimp [r]
    exact_mod_cast (upper_sandwich h (W+b)).trans_eq (congrArg (fun v => (v+h).choose h) eq)
  have ratio : ((W+X+h).choose h : ℝ) ≤ C * (1 + (X : ℝ)/W)^h := by
    have hh : ((W+X+h).choose h : ℝ) * (W : ℝ)^h ≤ ((W+h).choose h : ℝ) * ((W : ℝ) + X)^h := by
      exact_mod_cast choose_shell W X h
    dsimp [C]
    rw [composition_count, show 1+(X : ℝ)/W = ((W : ℝ)+X)/W by field_simp, div_pow,
      ← mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr hh
  have expo : (1+(X : ℝ)/W)^h ≤ Real.exp ((X : ℝ)/W*h) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp ((X : ℝ)/W)) h
  apply le_of_mul_le_mul_right (a := r) _ hr
  calc
    _ = θ*(Fintype.card (Weighted h (W+b))*r) := by ring
    _ ≤ θ*(C*Real.exp ((X : ℝ)/W*h)) :=
      mul_le_mul_of_nonneg_left (upper.trans (ratio.trans (mul_le_mul_of_nonneg_left expo (by dsimp [C]; positivity)))) hθ.le
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right key (Real.exp_pos ((X : ℝ)/W*h)).le using 1 <;> ring

end EllipticCodes.Lattice
