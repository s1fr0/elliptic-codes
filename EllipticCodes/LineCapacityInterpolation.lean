module

public import EllipticCodes.ParameterizedEquation

/-! Uniform parameter choice for the interpolation equation on a received line. -/

@[expose] public section

namespace EllipticCodes
universe u v
open MvPolynomial Finset

theorem capacity_line_interpolation {δ : ℝ} (positive : 0 < δ) (bounded : δ < 1) :
    ∃ h B : ℕ, ∀ (F : Type u) (I : Type v) [Field F] [Fintype I],
      ∀ (a b : F) (k A p : ℕ) [CharP F p],
      0 < Fintype.card I → (k : ℝ)+δ*Fintype.card I ≤ A → A ≤ Fintype.card I →
      8*((h : ℝ)+1) ≤ δ*Fintype.card I → (h+1)^3 ≤ p →
      ∀ (P : I → {xy : F × F // (shortModel a b).Equation xy.1 xy.2}),
        Function.Injective P → (∀ i, (shortModel a b).Nonsingular (P i).val.1 (P i).val.2) →
      ∀ u v : I → F, ∃ Q : MvPolynomial (Option (Fin ((h+1)+1))) (shortModel a b).CoordinateRing,
        Q.totalDegree ≤ 2*B ∧ ∀ z : F, let T := sliceAt (algebraMap F (shortModel a b).CoordinateRing z) Q
        T ≠ 0 ∧ T.totalDegree ≤ B ∧ ∀ f, PoleBound (shortModel a b) k f →
        A ≤ (agree (fun i => pointEval (shortModel a b) (P i) f) (line u v z)).card →
        eval (fun j : Fin ((h+1)+1) => (invariantDerivation (shortModel a b))^[j.val] f) T = 0 := by
  obtain ⟨h, lower, params⟩ := Lattice.elliptic_surplus positive bounded
  let d := h+1
  let m := d^3
  let θ := δ/32
  let s := ⌊θ*(m:ℝ)⌋₊
  let W := Lattice.shellWeight θ d
  let S := Lattice.shellDegree θ d
  let B := ⌊(1+4*θ)*(m:ℝ)⌋₊
  refine ⟨h,B,?_⟩
  intro F I _ _ a b k A p _ hn gap length big prec P distinct smooth u v
  let H := ⌊δ*(m:ℝ)*Fintype.card I/4⌋₊
  obtain ⟨surplus,budget,degree⟩ := params _ k A hn gap length big
  have ds : 2 ≤ d := by
    by_contra! bad
    have hh : h = 0 := by dsimp [d] at bad; omega
    simp [hh] at lower
    linarith
  have small : s ≤ m := by
    apply Nat.floor_le_of_le
    dsimp [θ]
    nlinarith [mul_nonneg (sub_nonneg.mpr bounded.le) (Nat.cast_nonneg (α := ℝ) m)]
  have order : d < m := by
    dsimp [m]
    nlinarith [Nat.mul_le_mul_left d ds, Nat.mul_le_mul_left (d*d) ds]
  refine elliptic_line_equation (E := JetIndex h W S s) (W := W) (H := H) a b P distinct smooth u v
    supportedPowers (powers_injective h W S s) ?_ ?_ ?_ prec order ?_ budget
  · intro j
    exact (Nat.le_of_lt_succ j.2.1.isLt).trans small
  · exact fun j => j.2.2.val.property
  · intro j
    have hS := (mem_filter.mp j.2.2.property).2
    have h1 := Nat.le_of_lt_succ j.1.isLt
    have h2 := Nat.le_of_lt_succ j.2.1.isLt
    change 2*s+S ≤ B at degree
    simp only [Fin.sum_univ_succ, supportedPowers, Fin.cases_zero, Fin.cases_succ]
    omega
  · let rows := 2*d^8*Fintype.card (Lattice.Weighted h (W+m))
    change 2 * Fintype.card I * rows < (Lattice.goodWeighted h W S).card*(s+1)^2*max 1 H at surplus
    simp only [JetIndex, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    calc
      _ < (Lattice.goodWeighted h W S).card*(s+1)^2*max 1 H := surplus
      _ = _ := by ring


end EllipticCodes
