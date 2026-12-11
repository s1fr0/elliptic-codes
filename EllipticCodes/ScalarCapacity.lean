module

public import EllipticCodes.EllipticInterpolation
public import EllipticCodes.ScalarSupport
public import EllipticCodes.BoundedDimension

/-! The unconditional scalar list-size conclusion of Theorem 1.1,
uniform over fields, smooth prescribed domains, dimensions and words. -/

@[expose] public section

namespace EllipticCodes

universe u v

private theorem absorbed {n : ℕ} (hn : 2 ≤ n) (c : ℕ) : c ≤ n^c := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h : 0 < n^c := pow_pos (by omega) _
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left (n^c) hn]

theorem count_exponent (b d : ℕ) : ∃ e : ℕ, ∀ n k : ℕ, 2 ≤ n → k ≤ n →
    ((d+2)^b*(d+1))*((n*(1+2*k*b)+(d+1)).choose (n*(1+2*k*b))) ≤ n^e := by
  let chart := (d+2)^b*(d+1)
  let C := 2*b+d+2
  refine ⟨chart + (C+2)*(d+1), ?_⟩
  intro n k hn hk
  have nn : n ≤ n^2 := by nlinarith [Nat.mul_le_mul_left n hn]
  have one : 1 ≤ n^2 := by omega
  have delta : n*(1+2*k*b)+(d+1) ≤ C*n^2 := by
    dsimp [C]
    nlinarith only [Nat.mul_le_mul_left (2*n*b) hk, Nat.mul_le_mul_left (d+1) one, nn]
  have base : n*(1+2*k*b)+(d+1) ≤ n^(C+2) :=
    delta.trans (by rw [pow_add]; exact Nat.mul_le_mul_right _ (absorbed hn C))
  rw [Nat.choose_symm_add, pow_add, pow_mul n (C+2) (d+1)]
  exact Nat.mul_le_mul (absorbed hn chart) ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left base _))

/-- For each fixed gap the polynomial list bound holds simultaneously for all
short Weierstrass curves and all prescribed smooth evaluation domains. -/
theorem elliptic_capacity_list {δ : ℝ} (positive : 0 < δ) (bounded : δ < 1) :
    ∃ c : ℕ, ∀ (F : Type u) (I : Type v) [Field F] [Fintype I] (a b : F)
      (k A p : ℕ) [CharP F p], 0 < k → k < Fintype.card I → max 3 k < p →
      (k : ℝ)+δ*Fintype.card I ≤ A → A ≤ Fintype.card I →
      ∀ (P : I → {xy : F × F // (shortModel a b).Equation xy.1 xy.2}),
        Function.Injective P → (∀ i, (shortModel a b).Nonsingular (P i).val.1 (P i).val.2) →
      ∀ w : I → F, ∃ l : Finset (shortModel a b).CoordinateRing, l.card ≤ (Fintype.card I)^c ∧
        ∀ f, f ∈ l ↔ PoleBound (shortModel a b) k f ∧
          A ≤ (agree (fun i => pointEval (shortModel a b) (P i) f) w).card := by
  obtain ⟨h,B,interpolate⟩ := capacity_scalar_interpolation.{u,v} positive bounded
  obtain ⟨e,bound⟩ := count_exponent B (h+1)
  let M := max (max ((h+1)^3) B) ⌈8*((h:ℝ)+1)/δ⌉₊
  refine ⟨max e (M+1), ?_⟩
  intro F I _ _ a b k A p _ hk hn hp gap length P distinct smooth w
  let n := Fintype.card I
  have npos : 0 < n := hk.trans hn
  have nr : (0:ℝ) < n := by exact_mod_cast npos
  have kA : k < A := by exact_mod_cast (show (k:ℝ) < A by linarith [mul_pos positive nr])
  by_cases low : k ≤ M
  · obtain ⟨l,card,spec⟩ := elliptic_erasure_list (shortModel a b) P distinct w k A kA
    exact ⟨l,card.trans ((Nat.choose_le_pow ..).trans
      (Nat.pow_le_pow_right npos (by omega : k+1 ≤ max e (M+1)))),spec⟩
  · have small : B < p := by dsimp [M] at low; omega
    have prec : (h+1)^3 ≤ p := by dsimp [M] at low; omega
    have big : 8*((h:ℝ)+1) ≤ δ*n := by
      have cut : ⌈8*((h:ℝ)+1)/δ⌉₊ ≤ n := by dsimp [M] at low; omega
      have realCut : (⌈8*((h:ℝ)+1)/δ⌉₊ : ℝ) ≤ n := by exact_mod_cast cut
      have H := (Nat.le_ceil (8*((h:ℝ)+1)/δ)).trans realCut
      simpa [mul_comm] using (div_le_iff₀ positive).mp H
    obtain ⟨Q,nz,degree,contains⟩ := interpolate F I a b k A p npos gap length big prec P distinct smooth w
    let : Nonempty I := Fintype.card_pos_iff.mp npos
    obtain ⟨l,card,spec⟩ := elliptic_list_of_equation (shortModel a b) P distinct smooth hk
      (by omega : k < p) kA w Q nz degree small contains
    have counts := bound n k (by omega) hn.le
    exact ⟨l,card.trans (counts.trans (Nat.pow_le_pow_right npos (le_max_left ..))),spec⟩

end EllipticCodes
