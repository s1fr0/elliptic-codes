module

public import EllipticCodes.PoleArithmetic
public import EllipticCodes.GeometricInterpolation
public import EllipticCodes.Surplus

/-! Construction of a nonzero scalar differential equation on a short
Weierstrass curve satisfied globally by every sufficiently close message. -/

@[expose] public section

namespace EllipticCodes

universe u v

open MvPolynomial Finset
open scoped Polynomial

variable {F I E : Type*} [Field F] [Fintype I] [Fintype E]

abbrev PoleIndex (H : ℕ) := Fin ((H/2+1)+((H-1)/2))

noncomputable def assembled {σ : Type*} [Fintype σ] (W : WeierstrassCurve.Affine F)
    {H : ℕ} (e : E → σ → ℕ) (c : E × PoleIndex H → F) : MvPolynomial σ W.CoordinateRing :=
  let basis := Polynomial.degreeLT.basisProd F (H/2+1) ((H-1)/2)
  ∑ j, monomial (Finsupp.equivFunOnFinite.symm (e j))
    (messageFunction W H (∑ t, c (j,t) • basis t))

private theorem assembled_nonzero {σ : Type*} [Fintype σ] (W : WeierstrassCurve.Affine F)
    {H : ℕ} (e : E → σ → ℕ) (inj : Function.Injective e) (c : E × PoleIndex H → F)
    (nonzero : c ≠ 0) : assembled W e c ≠ 0 := by
  classical
  let basis := Polynomial.degreeLT.basisProd F (H/2+1) ((H-1)/2)
  let m (j : E) := Finsupp.equivFunOnFinite.symm (e j)
  have minj : Function.Injective m := Finsupp.equivFunOnFinite.symm.injective.comp inj
  intro zero
  apply nonzero
  ext ⟨j,t⟩
  have eq := congrArg (fun Q : MvPolynomial σ W.CoordinateRing => Q.coeff (m j)) zero
  have one : messageFunction W H (∑ t, c (j,t) • basis t) = 0 := by
    simp only [assembled, coeff_sum, coeff_monomial] at eq
    simpa [m, minj.eq_iff, basis] using eq
  have vec := messageFunction_injective W H (one.trans (map_zero _).symm)
  have coord := congrArg (fun v => basis.repr v t) vec
  simpa [map_sum, map_smul, Finsupp.single_apply] using coord

private theorem assembled_eval (a b : F) {h H : ℕ} (ex : E → Fin (h+1) → ℕ)
    (c : E × PoleIndex H → F) (f : (shortModel a b).CoordinateRing) :
    let W := shortModel a b
    let D := invariantDerivation W
    let basis := Polynomial.degreeLT.basisProd F (H/2+1) ((H-1)/2)
    eval (fun j : Fin (h+1) => D^[j.val] f) (assembled W ex c) =
      ∑ k, c k • specializeColumn D f (messageFunction W H (basis k.2)) (ex k.1) := by
  classical
  dsimp only
  rw [assembled, map_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp [map_sum, sum_mul, specializeColumn]

theorem equation_from_kernel (a b : F) {h H k A B p : ℕ} [CharP F p]
    (P : I → {xy : F × F // (shortModel a b).Equation xy.1 xy.2})
    (distinct : Function.Injective P) (smooth : ∀ i, (shortModel a b).Nonsingular (P i).val.1 (P i).val.2)
    (w : I → F) (ex : E → Fin ((h+1)+1) → ℕ) (inj : Function.Injective ex)
    (total : ∀ j, ∑ t, ex j t ≤ B) (prec : (h+1)^3 ≤ p) (order : h+1 < (h+1)^3)
    (budget : H+(k+(h+1))*B < (h+1)^3*A) (c : E × PoleIndex H → F) (nz : c ≠ 0)
    (matching : ∀ f i, pointEval (shortModel a b) (P i) f = w i →
      localJet (invariantDerivation (shortModel a b)) (pointEval (shortModel a b) (P i)) ((h+1)^3) prec
        (∑ j, c j • specializeColumn (invariantDerivation (shortModel a b)) f
          (messageFunction (shortModel a b) H (Polynomial.degreeLT.basisProd F (H/2+1) ((H-1)/2) j.2)) (ex j.1)) = 0) :
    let Q := assembled (shortModel a b) ex c
    Q ≠ 0 ∧ Q.totalDegree ≤ B ∧ ∀ f, PoleBound (shortModel a b) k f →
      A ≤ (agree (fun i => pointEval (shortModel a b) (P i) f) w).card →
      eval (fun j : Fin ((h+1)+1) => (invariantDerivation (shortModel a b))^[j.val] f) Q = 0 := by
  classical
  let C := shortModel a b
  let D := invariantDerivation C
  let basis := Polynomial.degreeLT.basisProd F (H/2+1) ((H-1)/2)
  let phi (j : E × PoleIndex H) := messageFunction C H (basis j.2)
  refine ⟨assembled_nonzero C ex inj c nz, ?_, ?_⟩
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_monomial_le ..).trans
    simpa [Finsupp.sum_fintype] using total j
  · intro f hf many
    rw [assembled_eval]
    let G := ∑ j, c j • specializeColumn D f (phi j) (ex j.1)
    let s := agree (fun i => pointEval C (P i) f) w
    have cap : PoleBound C (H+(k+(h+1))*B) G := by
      apply poleBound_sum
      intro j
      have fac (i : Fin ((h+1)+1)) := poleBound_pow C (short_iterated_pole a b hf i.val) (ex j.1 i)
      have pr := poleBound_prod C univ _ _ fac
      have coeff := (messageFunction_range C H _).mp ⟨basis j.2,rfl⟩
      have combined := poleBound_mul C coeff pr
      apply combined.trans
      exact_mod_cast (show H + ∑ i, ex j.1 i * (k+i.val) ≤ H+(k+(h+1))*B from by
        apply Nat.add_le_add_left
        calc
          _ ≤ ∑ i, ex j.1 i * (k+(h+1)) :=
            sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by have := i.isLt; omega)
          _ = (∑ i, ex j.1 i)*(k+(h+1)) := (sum_mul ..).symm
          _ ≤ _ := (Nat.mul_le_mul_right _ (total j.1)).trans_eq (by ring))
    change G = 0
    by_contra nz
    have multi := smooth_jet_bound C (fun i : s => P i) (distinct.comp Subtype.val_injective)
      (fun i => smooth i) prec (by omega) nz (fun i =>
        (localJet_eq_zero_iff D (pointEval C (P i)) prec G).mp (matching f i (mem_agree.mp i.property)))
    have hi := Polynomial.natDegree_le_iff_degree_le.mpr cap
    have lo : (h+1)^3*A ≤ s.card*(h+1)^3 := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right ((h+1)^3) many
    simp only [Fintype.card_coe] at multi
    omega

theorem elliptic_scalar_equation (a b : F) {h W H k A B p : ℕ} [CharP F p]
    (P : I → {xy : F × F // (shortModel a b).Equation xy.1 xy.2})
    (distinct : Function.Injective P) (smooth : ∀ i, (shortModel a b).Nonsingular (P i).val.1 (P i).val.2)
    (w : I → F) (ex : E → Fin ((h+1)+1) → ℕ) (inj : Function.Injective ex)
    (first : ∀ j, ex j (0 : Fin (h+1)).succ ≤ (h+1)^3)
    (higher : ∀ j, Lattice.weight (fun i : Fin h => ex j i.succ.succ) ≤ W)
    (total : ∀ j, ∑ t, ex j t ≤ B)
    (prec : (h+1)^3 ≤ p) (order : h+1 < (h+1)^3)
    (surplus : Fintype.card I * (2*(h+1)^8*Fintype.card (Lattice.Weighted h (W+(h+1)^3))) <
      Fintype.card E * max 1 H) (budget : H+(k+(h+1))*B < (h+1)^3*A) :
    ∃ Q : MvPolynomial (Fin ((h+1)+1)) (shortModel a b).CoordinateRing,
      Q ≠ 0 ∧ Q.totalDegree ≤ B ∧ ∀ f, PoleBound (shortModel a b) k f →
      A ≤ (agree (fun i => pointEval (shortModel a b) (P i) f) w).card →
      eval (fun j : Fin ((h+1)+1) => (invariantDerivation (shortModel a b))^[j.val] f) Q = 0 := by
  classical
  let C := shortModel a b
  let D := invariantDerivation C
  let basis := Polynomial.degreeLT.basisProd F (H/2+1) ((H-1)/2)
  let phi (j : E × PoleIndex H) := messageFunction C H (basis j.2)
  have dim : Fintype.card (E × PoleIndex H) = Fintype.card E * max 1 H := by
    rw [Fintype.card_prod, Fintype.card_fin]
    congr 1
    omega
  obtain ⟨c,nonzero,matching⟩ := scalar_interpolation_kernel D (fun i => pointEval C (P i)) w
    phi (fun j => ex j.1) (fun j => first j.1) (fun j => higher j.1) prec order (dim ▸ surplus)
  exact ⟨assembled C ex c, equation_from_kernel a b P distinct smooth w ex inj total prec order budget c nonzero matching⟩

abbrev JetIndex (h W S s : ℕ) :=
  Fin (s+1) × Fin (s+1) × (Lattice.goodWeighted h W S)

def supportedPowers {h W S s : ℕ} (j : JetIndex h W S s) : Fin ((h+1)+1) → ℕ :=
  Fin.cases j.1.val (Fin.cases j.2.1.val j.2.2.val.val)

theorem powers_injective (h W S s : ℕ) : Function.Injective (@supportedPowers h W S s) := by
  intro a b eq
  apply Prod.ext
  · exact Fin.ext (congrFun eq 0)
  apply Prod.ext
  · exact Fin.ext (congrFun eq (0 : Fin (h+1)).succ)
  apply Subtype.ext
  apply Subtype.ext
  funext i
  exact congrFun eq i.succ.succ

/-- At any fixed gap from capacity the order and jet degree are uniform
constants. Over every prescribed smooth domain long enough for this branch,
one nonzero bounded-order equation contains the complete scalar list. -/
theorem capacity_scalar_interpolation {δ : ℝ} (positive : 0 < δ) (bounded : δ < 1) :
    ∃ h B : ℕ, ∀ (F : Type u) (I : Type v) [Field F] [Fintype I],
      ∀ (a b : F) (k A p : ℕ) [CharP F p],
      0 < Fintype.card I → (k : ℝ)+δ*Fintype.card I ≤ A → A ≤ Fintype.card I →
      8*((h : ℝ)+1) ≤ δ*Fintype.card I → (h+1)^3 ≤ p →
      ∀ (P : I → {xy : F × F // (shortModel a b).Equation xy.1 xy.2}),
        Function.Injective P → (∀ i, (shortModel a b).Nonsingular (P i).val.1 (P i).val.2) →
      ∀ w : I → F, ∃ Q : MvPolynomial (Fin ((h+1)+1)) (shortModel a b).CoordinateRing,
        Q ≠ 0 ∧ Q.totalDegree ≤ B ∧ ∀ f, PoleBound (shortModel a b) k f →
        A ≤ (agree (fun i => pointEval (shortModel a b) (P i) f) w).card →
        eval (fun j : Fin ((h+1)+1) => (invariantDerivation (shortModel a b))^[j.val] f) Q = 0 := by
  obtain ⟨h, lower, params⟩ := Lattice.elliptic_surplus positive bounded
  let d := h+1
  let m := d^3
  let θ := δ/32
  let s := ⌊θ*(m:ℝ)⌋₊
  let W := Lattice.shellWeight θ d
  let S := Lattice.shellDegree θ d
  let B := ⌊(1+4*θ)*(m:ℝ)⌋₊
  refine ⟨h,B,?_⟩
  intro F I _ _ a b k A p _ hn gap length big prec P distinct smooth w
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
  refine elliptic_scalar_equation (E := JetIndex h W S s) (W := W) (H := H) a b P distinct smooth w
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
      _ ≤ 2*Fintype.card I*rows := Nat.mul_le_mul_right rows (by omega)
      _ < _ := surplus
      _ = _ := by ring

end EllipticCodes
