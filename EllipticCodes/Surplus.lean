module

public import EllipticCodes.RankEstimate

/-! The numerical parameter choice for the high-rate elliptic interpolation
step. The coefficient count is the dimension of the full rectangular pole
support and the target bound applies to every choice of received symbols. -/

@[expose] public section

namespace EllipticCodes.Lattice

theorem good_weighted_positive (h W S : ℕ) : 0 < (goodWeighted h W S).card := by
  apply Finset.card_pos.mpr
  let z : Weighted h W := ⟨fun _ => 0, by simp [weight]⟩
  exact ⟨z, by simp [goodWeighted, z]⟩

theorem elliptic_surplus {δ : ℝ} (positive : 0 < δ) (bounded : δ < 1) :
    ∃ h : ℕ, 16 ≤ (δ/32)*((h:ℝ)+1) ∧ ∀ n k A : ℕ, 0 < n → (k : ℝ)+δ*n ≤ A → A ≤ n →
      8*((h : ℝ)+1) ≤ δ*n →
      let d := h+1
      let m := d^3
      let θ := δ/32
      let H := ⌊δ*m*n/4⌋₊
      let s := ⌊θ*m⌋₊
      let B := ⌊(1+4*θ)*m⌋₊
      let W := shellWeight θ d
      let S := shellDegree θ d
      let N := (goodWeighted h W S).card * (s+1)^2 * max 1 H
      let R := 2*d^8*Fintype.card (Weighted h (W+m))
      2*n*R < N ∧ H+(k+d)*B < m*A ∧ 2*s+S ≤ B := by
  let θ := δ/32
  have θpos : 0 < θ := by dsimp [θ]; positivity
  have θsmall : θ ≤ 1 := by dsimp [θ]; linarith
  obtain ⟨h, order, loss⟩ := exists_rank_order θpos (η := δ*θ^2/32) (by positivity)
  refine ⟨h, by simpa [θ] using order, ?_⟩
  intro n k A hn hA hAn hlen
  dsimp only
  let d := h+1
  let m := d^3
  let H := ⌊δ*(m : ℝ)*n/4⌋₊
  let s := ⌊θ*(m : ℝ)⌋₊
  let B := ⌊(1+4*θ)*(m : ℝ)⌋₊
  let W := shellWeight θ d
  let S := shellDegree θ d
  let G := (goodWeighted h W S).card
  let R := 2*d^8*Fintype.card (Weighted h (W+m))
  change 2*n*R < G*(s+1)^2*max 1 H ∧ H+(k+d)*B < m*A ∧ 2*s+S ≤ B
  have hd : (1 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le h)
  have md : (d : ℝ) ≤ m := by
    simp only [m, Nat.cast_pow]
    nlinarith [mul_nonneg (by linarith : 0 ≤ (d : ℝ)-1) (sq_nonneg (d : ℝ))]
  have hm : (1 : ℝ) ≤ m := hd.trans md
  have hm0 : (0 : ℝ) < m := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have order' : (16 : ℝ) ≤ θ*d := by simpa [d] using order
  have length : 8*(d : ℝ) ≤ δ*n := by simpa [d] using hlen
  have θm : 1 ≤ θ*m := by linarith [mul_le_mul_of_nonneg_left md θpos.le]
  have nh : (A : ℝ) ≤ n := by exact_mod_cast hAn
  have Gpos : (0 : ℝ) < G := by dsimp [G]; exact_mod_cast good_weighted_positive h W S
  have dmn : 8 ≤ δ*(m:ℝ)*n := by
    have p := mul_le_mul_of_nonneg_right hm (mul_nonneg positive.le hn0.le)
    nlinarith
  have Hlo : δ*(m:ℝ)*n/8 ≤ H := by
    have f := Nat.lt_floor_add_one (δ*(m : ℝ)*n/4)
    dsimp [H]
    linarith
  have Hhi : (H : ℝ) ≤ δ*m*n/4 := Nat.floor_le (by positivity)
  have slo : θ*m ≤ (s : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have shi : (s : ℝ) ≤ θ*m := Nat.floor_le (by positivity)
  have Bhi : (B : ℝ) ≤ (1+4*θ)*m := Nat.floor_le (by positivity)
  have Sbound : (S : ℝ) < (1+3*θ/4)*m+1 := by
    simpa [S, shellDegree, m] using Nat.ceil_lt_add_one (a := (1+3*θ/4)*(d : ℝ)^3) (by positivity)
  have rank : θ * (R : ℝ) ≤ 14*Real.exp 1*G*(m:ℝ)^3*(d:ℝ)^(-θ/4) := by
    have eq : (m : ℝ)^3 = (d : ℝ)^9 := by simp [m]; ring
    rw [eq]
    exact local_rank_bound θpos θsmall order
  have tol : (R : ℝ) < G * (m : ℝ)^3 * (δ*θ^2/32) := by
    apply lt_of_mul_lt_mul_left (a := θ) _ θpos.le
    have loss' : 14*Real.exp 1*(d:ℝ)^(-θ/4) < θ*(δ*θ^2/32) := by simpa [d] using loss
    linarith only [rank, mul_lt_mul_of_pos_right loss' (mul_pos Gpos (pow_pos hm0 3))]
  constructor
  · have squared := mul_self_le_mul_self (by positivity : 0 ≤ θ*(m:ℝ)) slo
    have minH : δ*(m:ℝ)*n/8 ≤ ((max 1 H : ℕ) : ℝ) := Hlo.trans (by exact_mod_cast (le_max_right 1 H))
    have prod := mul_le_mul squared minH (by positivity) (by positivity)
    have lt := mul_lt_mul_of_pos_left tol (by positivity : (0 : ℝ) < 2*n)
    have result : 2*(n : ℝ)*R < G*((s:ℝ)+1)^2*(max 1 H : ℕ) := by
      nlinarith only [lt, mul_le_mul_of_nonneg_left prod Gpos.le,
        mul_pos (mul_pos (mul_pos Gpos (pow_pos hm0 3)) (mul_pos positive (pow_pos θpos 2))) hn0]
    exact_mod_cast result
  constructor
  · have cap : (k : ℝ)+d ≤ k+δ*n/8 := by linarith
    have prod := mul_le_mul cap Bhi (Nat.cast_nonneg _) (by positivity)
    have kn : (k : ℝ) ≤ n := by linarith [mul_nonneg positive.le hn0.le]
    have gap : (k : ℝ)+δ*n ≤ A := hA
    have result : (H : ℝ)+((k : ℝ)+d)*B < (m : ℝ)*A := by
      dsimp [θ] at prod
      nlinarith only [Hhi, prod, mul_le_mul_of_nonneg_left gap hm0.le,
        mul_le_mul_of_nonneg_right kn (mul_nonneg positive.le hm0.le),
        mul_pos (mul_pos positive hn0) hm0,
        mul_nonneg (mul_nonneg (sub_nonneg.mpr bounded.le) positive.le) (mul_nonneg hn0.le hm0.le)]
    exact_mod_cast result
  · apply Nat.le_floor
    push_cast
    linarith

end EllipticCodes.Lattice
