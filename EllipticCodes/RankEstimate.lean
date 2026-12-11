module

public import EllipticCodes.Shell
public import EllipticCodes.Interpolation

/-! The characteristic-independent rank envelope of Section 3, with
multiplicity d³, the stated floor/ceiling bounds and the explicit factor 14e. -/

@[expose] public section

namespace EllipticCodes.Lattice

open Finset Filter

noncomputable def shellWeight (θ : ℝ) (d : ℕ) : ℕ :=
  ⌊(1+θ/2)*(d : ℝ)*(d : ℝ)^3/(1+Real.log d)⌋₊

noncomputable def shellDegree (θ : ℝ) (d : ℕ) : ℕ :=
  ⌈(1+3*θ/4)*(d : ℝ)^3⌉₊

theorem shell_ratio {h : ℕ} {θ : ℝ} (pos : 0 < θ) (small : θ ≤ 1)
    (order : 16 ≤ θ*((h : ℝ)+1)) :
    θ * Fintype.card (Weighted h (shellWeight θ (h+1)+(h+1)^3)) ≤
      7 * (goodWeighted h (shellWeight θ (h+1)) (shellDegree θ (h+1))).card *
        Real.exp 1 * ((h : ℝ)+1) * ((h : ℝ)+1)^(-θ/4) := by
  let d : ℝ := h+1
  let m : ℝ := d^3
  let W := shellWeight θ (h+1)
  let S := shellDegree θ (h+1)
  let logScale := 1+Real.log d
  have hd : 1 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) h]
  have hd0 : 0 < d := by linarith
  have hm : 0 < m := by dsimp [m]; positivity
  have order' : 16 ≤ θ*d := order
  have log₁ : 1 ≤ logScale := by dsimp [logScale]; linarith [Real.log_nonneg hd]
  have logpos : 0 < logScale := by linarith
  have logd : logScale ≤ d := by dsimp [logScale]; linarith [Real.log_le_sub_one_of_pos hd0]
  have dm : d ≤ m := by dsimp [m]; nlinarith [sq_nonneg (d-1), mul_nonneg (by linarith : 0 ≤ d-1) (sq_nonneg d)]
  have wdef : W = ⌊(1+θ/2)*d*m/logScale⌋₊ := by simp [W, shellWeight, d, m, logScale]
  have wupper : (W : ℝ)*logScale ≤ (1+θ/2)*d*m := by
    apply (le_div_iff₀ logpos).mp
    rw [wdef]
    apply Nat.floor_le
    positivity
  have wlower : (1+7*θ/16)*d*m ≤ (W : ℝ)*logScale := by
    have hdent : logScale ≤ θ*d*m/16 := by
      have := mul_le_mul_of_nonneg_right order' hm.le
      linarith
    have floor := Nat.lt_floor_add_one ((1+θ/2)*d*m/logScale)
    rw [← wdef] at floor
    have := (div_lt_iff₀ logpos).mp floor
    linarith
  have wpos : 0 < W := by
    by_contra! hz
    have zero : W = 0 := by omega
    rw [zero, Nat.cast_zero, zero_mul] at wlower
    exact (not_le_of_gt (by positivity)) wlower
  have hh : 0 < h := by
    by_contra! hz
    have hzero : h = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_add, mul_one] at order
    linarith
  have harm : (harmonic h : ℝ) ≤ logScale := by
    apply (harmonic_le_one_add_log h).trans
    exact add_le_add_right (Real.log_le_log (by exact_mod_cast hh) (by dsimp [d]; linarith)) _
  have mean : (W : ℝ)/d * (harmonic h : ℝ) ≤ (1+θ/2)*m := by
    calc
      _ ≤ (W : ℝ)/d * logScale := mul_le_mul_of_nonneg_left harm (by positivity)
      _ = (W : ℝ)*logScale/d := by ring
      _ ≤ _ := (div_le_iff₀ hd0).mpr (by linarith only [wupper])
  have cutoff : (1+3*θ/4)*m ≤ (S : ℝ)+1 := by
    have eq : S = ⌈(1+3*θ/4)*m⌉₊ := by simp [S, shellDegree, m, d]
    rw [eq]
    linarith [Nat.le_ceil ((1+3*θ/4)*m)]
  have pad : (enlarged h ((h+1)^3) : ℝ) ≤ (1+θ/32)*m := by
    have sum := Finset.sum_range_id_mul_two h
    have matchSum : (∑ i : Fin h, i.val) = ∑ i ∈ range h, i := Fin.sum_univ_eq_sum_range id h
    have size : (∑ i : Fin h, i.val)*2 ≤ (h+1)^2 := by
      rw [matchSum, sum]
      nlinarith [Nat.sub_le h 1, Nat.mul_le_mul_left h (Nat.sub_le h 1)]
    have cast : (∑ i : Fin h, (i.val : ℝ))*2 ≤ d^2 := by dsimp [d]; exact_mod_cast size
    have enough := mul_le_mul_of_nonneg_right order' (sq_nonneg d)
    simp only [enlarged, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_sum]
    change d^3 + _ ≤ (1+θ/32)*d^3
    nlinarith
  have frac : 1+θ/32 ≤ (1-θ/4)*(1+7*θ/16) := by nlinarith [mul_nonneg pos.le (sub_nonneg.mpr small)]
  have inc : 0 < 1-θ/4 := by linarith
  have expo : (enlarged h ((h+1)^3) : ℝ)/W*h ≤ logScale*(1-θ/4) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast wpos : 0 < (W : ℝ))]
    calc
      _ ≤ ((1+θ/32)*m)*d := mul_le_mul pad (by dsimp [d]; linarith) (Nat.cast_nonneg _) (by positivity)
      _ ≤ ((1-θ/4)*(1+7*θ/16))*m*d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right frac hm.le) hd0.le
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left wlower inc.le
        linarith only [this]
  have expbound : Real.exp (logScale*(1-θ/4)) ≤ Real.exp 1 * d * d^(-θ/4) := by
    rw [Real.rpow_def_of_pos hd0, ← Real.exp_log hd0] at ⊢
    simp only [Real.log_exp]
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    dsimp [logScale]
    linarith
  have bound := shell_exponential (b := (h+1)^3) hm wpos pos cutoff mean
  change θ * Fintype.card (Weighted h (W+(h+1)^3)) ≤ 7*(goodWeighted h W S).card*Real.exp 1*d*d^(-θ/4)
  calc
    _ ≤ _ := bound
    _ ≤ 7*(goodWeighted h W S).card * (Real.exp 1*d*d^(-θ/4)) := by
      apply mul_le_mul _ ((Real.exp_le_exp.mpr expo).trans expbound) (Real.exp_pos _).le (by positivity)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      linarith
    _ = _ := by ring

/-- Cardinality bound on the local substitution target envelope in Section 3. -/
theorem local_rank_bound {h : ℕ} {θ : ℝ} (pos : 0 < θ) (small : θ ≤ 1)
    (order : 16 ≤ θ*((h : ℝ)+1)) :
    let d := h+1
    let W := shellWeight θ d
    let S := shellDegree θ d
    θ * ((2*d^8*Fintype.card (Weighted h (W+d^3)) : ℕ) : ℝ) ≤
      14*Real.exp 1*(goodWeighted h W S).card*(d : ℝ)^9*(d : ℝ)^(-θ/4) := by
  dsimp only
  push_cast
  have hbound := mul_le_mul_of_nonneg_left (shell_ratio pos small order)
      (by positivity : 0 ≤ 2*((h : ℝ)+1)^8)
  convert hbound using 1 <;> ring

/-- A single derivative order makes the target loss as small as prescribed.
The selected order works for every block length and every coefficient field. -/
theorem exists_rank_order {θ η : ℝ} (pos : 0 < θ) (loss : 0 < η) :
    ∃ h : ℕ, 16 ≤ θ*((h : ℝ)+1) ∧
      14*Real.exp 1*((h : ℝ)+1)^(-θ/4) < θ*η := by
  have ht := (tendsto_rpow_neg_atTop (by positivity : 0 < θ/4)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : ∀ᶠ (d : ℕ) in Filter.atTop, (d : ℝ)^(-(θ/4)) < θ*η/(14*Real.exp 1) :=
    ht.eventually (gt_mem_nhds (by positivity))
  obtain ⟨d₀, hd₀⟩ := Filter.eventually_atTop.mp hlim
  obtain ⟨h, hh⟩ := exists_nat_gt (16/θ)
  let k := max h d₀
  have hkh : h ≤ k+1 := (le_max_left ..).trans (Nat.le_succ _)
  have hkd : d₀ ≤ k+1 := (le_max_right ..).trans (Nat.le_succ _)
  refine ⟨k, ?_, ?_⟩
  · have above := hh.le.trans (show (h : ℝ) ≤ k+1 by exact_mod_cast hkh)
    linarith only [(div_le_iff₀ pos).mp above]
  · have hsmall := (lt_div_iff₀ (by positivity : (0 : ℝ) < 14*Real.exp 1)).mp (hd₀ _ hkd)
    simpa [Nat.cast_add, neg_div, mul_comm] using hsmall

end EllipticCodes.Lattice
