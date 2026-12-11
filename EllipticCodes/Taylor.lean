/-
The binomial induction in iterate_leibniz generalizes the proof of
Polynomial.iterate_derivative_mul in mathlib, licensed under Apache 2.0.
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Product and reverse-Taylor identities for derivatives below the characteristic. -/

@[expose] public section

namespace EllipticCodes

open Finset
variable {F : Type*} [Field F]

section Leibniz
variable {K : Type*} [CommRing K] [Algebra F K]

theorem iterate_leibniz (D : Derivation F K K) {n} (p q : K) :
    D^[n] (p * q) =
      ∑ k ∈ range n.succ, (n.choose k • (D^[n - k] p * D^[k] q)) := by
  induction n with
  | zero =>
    simp [Finset.range]
  | succ n IH =>
    calc
      D^[n + 1] (p * q) =
          D (∑ k ∈ range n.succ,
              n.choose k • (D^[n - k] p * D^[k] q)) := by
        rw [Function.iterate_succ_apply', IH]
      _ = (∑ k ∈ range n.succ,
            n.choose k • (D^[n - k + 1] p * D^[k] q)) +
          ∑ k ∈ range n.succ,
            n.choose k • (D^[n - k] p * D^[k + 1] q) := by
        have dsum (s : Finset ℕ) (f : ℕ → K) : D (∑ k ∈ s, f k) = ∑ k ∈ s, D (f k) :=
          map_sum D.toLinearMap f s
        have dsmul (k : ℕ) (a : K) : D (k • a) = k • D a := map_nsmul D.toLinearMap k a
        simp only [Nat.succ_eq_add_one, dsum, dsmul, D.leibniz, smul_eq_mul, Function.iterate_succ', Function.comp_apply]
        simp_rw [nsmul_add, sum_add_distrib]
        rw [add_comm]
        congr 1
        apply sum_congr rfl
        intro k hk
        congr 1
        ring
      _ = (∑ k ∈ range n.succ,
                n.choose k.succ • (D^[n - k] p * D^[k + 1] q)) +
              1 • (D^[n + 1] p * D^[0] q) +
            ∑ k ∈ range n.succ, n.choose k • (D^[n - k] p * D^[k + 1] q) :=
        ?_
      _ = ((∑ k ∈ range n.succ, n.choose k • (D^[n - k] p * D^[k + 1] q)) +
              ∑ k ∈ range n.succ,
                n.choose k.succ • (D^[n - k] p * D^[k + 1] q)) +
            1 • (D^[n + 1] p * D^[0] q) := by
        rw [add_comm, add_assoc]
      _ = (∑ i ∈ range n.succ,
              (n + 1).choose (i + 1) • (D^[n + 1 - (i + 1)] p * D^[i + 1] q)) +
            1 • (D^[n + 1] p * D^[0] q) := by
        simp_rw [Nat.choose_succ_succ, Nat.succ_sub_succ, add_smul, sum_add_distrib]
      _ = ∑ k ∈ range n.succ.succ,
            n.succ.choose k • (D^[n.succ - k] p * D^[k] q) := by
        rw [sum_range_succ' _ n.succ, Nat.choose_zero_right, tsub_zero]
    congr
    refine (sum_range_succ' _ _).trans (congr_arg₂ (· + ·) ?_ ?_)
    · rw [sum_range_succ, Nat.choose_succ_self, zero_smul, add_zero]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      congr
      lia
    · rw [Nat.choose_zero_right, tsub_zero]


end Leibniz

variable {K : Type*} [Field K] [Algebra F K]

theorem factorial_cast_nonzero {p n : ℕ} [CharP K p] (h : n < p) :
    (n.factorial : K) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    exact (CharP.cast_eq_zero_iff K p (n+1)).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) h)

/-- Below the characteristic the divided iterates have the formal product rule. -/
theorem divided_leibniz {p n : ℕ} [CharP K p] (D : Derivation F K K)
    (hn : n < p) (f g : K) :
    D^[n] (f*g) / n.factorial =
      ∑ j ∈ range (n+1), (D^[n-j] f / (n-j).factorial) * (D^[j] g / j.factorial) := by
  rw [iterate_leibniz, Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa using hj
  have fact : (n.choose j : K) * (j.factorial : K) * ((n-j).factorial : K) = n.factorial := by
    simpa using congrArg (Nat.castRingHom K) (Nat.choose_mul_factorial_mul_factorial hj')
  have n0 := factorial_cast_nonzero (K := K) hn
  have j0 := factorial_cast_nonzero (K := K) (hj'.trans_lt hn)
  have nj0 := factorial_cast_nonzero (K := K) ((Nat.sub_le n j).trans_lt hn)
  rw [nsmul_eq_mul]
  field_simp
  rw [← fact]
  ring

/-- The scalar binomial cancellation in every positive reverse Taylor coefficient. -/
theorem reverse_taylor_scalar {p s : ℕ} [CharP K p] (f : K)
    (hs : 0 < s) (hp : s < p) :
    (∑ j ∈ range (s+1), (-1 : K)^j * f /
      ((j.factorial : K) * ((s-j).factorial : K))) = 0 := by
  have alt : (∑ j ∈ range (s+1), (-1 : K)^j * (s.choose j : K)) = 0 := by
    simpa using congrArg (Int.castRingHom K) (Int.alternating_sum_range_choose_of_ne hs.ne')
  calc
    _ = ∑ j ∈ range (s+1), ((-1 : K)^j * (s.choose j : K)) * (f / s.factorial) := by
      apply sum_congr rfl
      intro j hj
      have h : j ≤ s := by simpa using hj
      have fact : (s.choose j : K) * (j.factorial : K) * ((s-j).factorial : K) = s.factorial := by
        simpa using congrArg (Nat.castRingHom K) (Nat.choose_mul_factorial_mul_factorial h)
      have s0 := factorial_cast_nonzero (K := K) hp
      have j0 := factorial_cast_nonzero (K := K) (h.trans_lt hp)
      have sj0 := factorial_cast_nonzero (K := K) ((Nat.sub_le s j).trans_lt hp)
      field_simp
      rw [← fact]
      ring
    _ = 0 := by rw [← Finset.sum_mul, alt, zero_mul]

/-- The cancellation also applies after evaluating derivatives at a rational point. -/
theorem reverse_taylor_evaluated {A : Type*} {p s : ℕ} [CharP K p] (D : A → A) (e : A → K)
    (f : A) (hs : 0 < s) (hp : s < p) :
    (∑ j ∈ range (s+1), (-1 : K)^j * e (D^[s-j] (D^[j] f)) /
      ((j.factorial : K) * ((s-j).factorial : K))) = 0 := by
  convert reverse_taylor_scalar (e (D^[s] f)) hs hp using 1
  apply sum_congr rfl
  intro j hj
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by simpa using hj : j ≤ s)]

theorem reverse_taylor_coefficient {p s : ℕ} [CharP K p] (D : K → K) (f : K)
    (hs : 0 < s) (hp : s < p) :
    (∑ j ∈ range (s+1), (-1 : K)^j * D^[s-j] (D^[j] f) /
      ((j.factorial : K) * ((s-j).factorial : K))) = 0 :=
  reverse_taylor_evaluated D id f hs hp

end EllipticCodes
