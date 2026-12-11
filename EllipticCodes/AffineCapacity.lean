module

public import EllipticCodes.AffineSupport
public import EllipticCodes.LineCapacityInterpolation
public import EllipticCodes.ScalarCapacity

/-! Uniform polynomial exception bound and exact-support lifting for every
affine received line on the full prescribed elliptic code. -/

@[expose] public section

namespace EllipticCodes
universe u v

theorem elliptic_capacity_mca {δ : ℝ} (positive : 0 < δ) (bounded : δ < 1) :
    ∃ c : ℕ, ∀ (F : Type u) (I : Type v) [Field F] [Fintype F] [Fintype I] (a b : F)
      (k A p : ℕ) [CharP F p], 0 < k → k < Fintype.card I → max 3 k < p →
      (k : ℝ)+δ*Fintype.card I ≤ A → A ≤ Fintype.card I →
      ∀ (P : I → {xy : F × F // (shortModel a b).Equation xy.1 xy.2}),
        Function.Injective P → (∀ i, (shortModel a b).Nonsingular (P i).val.1 (P i).val.2) →
      ∀ u v : I → F, ∃ T : Finset F, T.card ≤ (Fintype.card I)^c ∧
        ∀ z ∉ T, ∀ f : Message F k,
          A ≤ (agree (ellipticEncoder (shortModel a b) k P f) (line u v z)).card →
          ∃ f₀ f₁ : Message F k, f = f₀ + z • f₁ ∧ ∀ i,
            (ellipticEncoder (shortModel a b) k P f i = line u v z i ↔
              ellipticEncoder (shortModel a b) k P f₀ i = u i ∧ ellipticEncoder (shortModel a b) k P f₁ i = v i) := by
  obtain ⟨h,B,interpolate⟩ := capacity_line_interpolation.{u,v} positive bounded
  obtain ⟨e,bound⟩ := count_exponent (2*B) ((h+1)+1)
  let M := max (max ((h+1)^3) B) ⌈8*((h:ℝ)+1)/δ⌉₊
  refine ⟨max e (2*(M+1)), ?_⟩
  intro F I _ _ _ a b k A p _ hk hn hp gap length P distinct smooth u v
  let n := Fintype.card I
  have npos : 0 < n := hk.trans hn
  have nr : (0:ℝ) < n := by exact_mod_cast npos
  have kA : k < A := by exact_mod_cast (show (k:ℝ) < A by linarith [mul_pos positive nr])
  by_cases low : k ≤ M
  · obtain ⟨T,card,good⟩ := (elliptic_bounded_dimension (shortModel a b) hk hn kA P distinct).2 u v
    have square : n+1 ≤ n^2 := by
      have lower : 2 ≤ n := by omega
      nlinarith only [lower, Nat.mul_le_mul_left n lower]
    have count : (n+1)^(k+1) ≤ n^(2*(k+1)) := by rw [pow_mul]; exact Nat.pow_le_pow_left square _
    exact ⟨T,card.trans (count.trans (Nat.pow_le_pow_right npos (by omega))),good⟩
  · have small : B < p := by dsimp [M] at low; omega
    have prec : (h+1)^3 ≤ p := by dsimp [M] at low; omega
    have big : 8*((h:ℝ)+1) ≤ δ*n := by
      have cut : ⌈8*((h:ℝ)+1)/δ⌉₊ ≤ n := by dsimp [M] at low; omega
      have realCut : (⌈8*((h:ℝ)+1)/δ⌉₊ : ℝ) ≤ n := by exact_mod_cast cut
      have H := (Nat.le_ceil (8*((h:ℝ)+1)/δ)).trans realCut
      simpa [mul_comm] using (div_le_iff₀ positive).mp H
    obtain ⟨Q,degree,valid⟩ := interpolate F I a b k A p npos gap length big prec P distinct smooth u v
    let : Nonempty I := Fintype.card_pos_iff.mp npos
    obtain ⟨T,card,good⟩ := elliptic_line_of_equation (shortModel a b) P distinct smooth hk hn
      (by omega : k < p) u v Q degree small valid
    let d := h+1
    have coef : (d+3)^B*(d+1) ≤ ((d+1)+2)^(2*B)*((d+1)+1) := by
      apply Nat.mul_le_mul _ (by omega)
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have count := (Nat.mul_le_mul_right _ coef).trans (bound n k (by omega) hn.le)
    exact ⟨T,card.trans (count.trans (Nat.pow_le_pow_right npos (le_max_left ..))),good⟩

end EllipticCodes
