module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! Descent through singular solutions of a specialized differential equation. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial Finsupp

variable {K σ : Type*} [CommRing K] [IsDomain K]

theorem partial_nonzero_of_occurs (p : ℕ) [CharP K p] (Q : MvPolynomial σ K) {i : σ}
    (occurs : i ∈ Q.vars) (bound : Q.totalDegree < p) : pderiv i Q ≠ 0 := by
  classical
  obtain ⟨m, hm, hi⟩ := (mem_vars_iff_mem_support i).mp occurs
  have pos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have lt : m i < p := ((degreeOf_le_iff.mp (degreeOf_le_totalDegree Q i)) m hm).trans_lt bound
  have scalar : (m i : K) ≠ 0 := (CharP.cast_eq_zero_iff K p (m i)).not.mpr
    (Nat.not_dvd_of_pos_of_lt pos lt)
  have one_le : Finsupp.single i 1 ≤ m := by
    intro j
    by_cases h : i = j
    · subst j
      simp only [Finsupp.single_eq_same]
      omega
    · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
  let t := m - Finsupp.single i 1
  have ht : t + Finsupp.single i 1 = m := tsub_add_cancel_of_le one_le
  have hc : t i + 1 = m i := by simpa using DFunLike.congr_fun ht i
  intro hz
  have eq := congrArg (fun P : MvPolynomial σ K => P.coeff t) hz
  rw [coeff_pderiv, ht, ← Nat.cast_add_one, hc] at eq
  exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) scalar) (by simpa using eq)

omit [IsDomain K] in
theorem partial_degree_drop (Q : MvPolynomial σ K) (i : σ) (h : pderiv i Q ≠ 0) :
    (pderiv i Q).totalDegree < Q.totalDegree := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr h)
    (fun s : σ →₀ ℕ => s.toMultiset.card)
  have hn := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_pderiv] at hn
  have lifted : m + Finsupp.single i 1 ∈ Q.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hn)
  have b := MvPolynomial.le_totalDegree lifted
  rw [totalDegree_eq, hmax]
  have enlarged := (Finsupp.card_toMultiset _).trans_le b
  simp only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul,
    Multiset.card_add, Multiset.card_singleton] at enlarged
  omega

/-- A stage is obtained by differentiating the highest jet variable present
in the specialized equation a finite number of times. -/
inductive Stage {d : ℕ} (Q : MvPolynomial (Fin d) K) : MvPolynomial (Fin d) K → Prop
  | start : Stage Q Q
  | next {T} (prev : Stage Q T) (i : Fin d) (occurs : i ∈ T.vars)
      (highest : ∀ j ∈ T.vars, j ≤ i) : Stage Q (pderiv i T)

/-- Every true zero of a nonzero equation below the characteristic admits
a stage with nonzero separant at that zero, including singular initial jets. -/
theorem regular_stage {d p : ℕ} [CharP K p] (Q : MvPolynomial (Fin d) K)
    (x : Fin d → K) (nonzero : Q ≠ 0) (root : aeval x Q = 0) (bound : Q.totalDegree < p) :
    ∃ T i, Stage Q T ∧ aeval x T = 0 ∧ i ∈ T.vars ∧
      (∀ j ∈ T.vars, j ≤ i) ∧ aeval x (pderiv i T) ≠ 0 := by
  classical
  suffices go : ∀ n (T : MvPolynomial (Fin d) K), T.totalDegree = n → Stage Q T →
      T ≠ 0 → aeval x T = 0 → n < p → ∃ U i, Stage Q U ∧ aeval x U = 0 ∧
      i ∈ U.vars ∧ (∀ j ∈ U.vars, j ≤ i) ∧ aeval x (pderiv i U) ≠ 0 from
    go _ Q rfl .start nonzero root bound
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hdegree st hn ht hp
    have nonempty : T.vars.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro he
      have hc := (vars_eq_empty_iff_eq_C.mp he)
      rw [hc, aeval_C] at ht
      change T.coeff 0 = 0 at ht
      exact hn (hc.trans (by simp [ht]))
    let i := T.vars.max' nonempty
    have hi := T.vars.max'_mem nonempty
    have highest : ∀ j ∈ T.vars, j ≤ i := fun j hj => Finset.le_max' _ _ hj
    have sep := partial_nonzero_of_occurs p T hi (hdegree.trans_lt hp)
    by_cases hz : aeval x (pderiv i T) = 0
    · have drop := (partial_degree_drop T i sep).trans_eq hdegree
      exact ih _ drop _ rfl (.next st i hi highest) sep hz (drop.trans hp)
    · exact ⟨T, i, st, ht, hi, highest, hz⟩

end EllipticCodes
