module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.Ring

/-! Clearing the separant denominators in repeated implicit differentiation. -/

@[expose] public section

namespace EllipticCodes

variable {R F K : Type*} [CommRing R] [Field F]

/-- Numerator after t differentiations, before padding to a common denominator. -/
def jetNumerator (V : R → R) (S initial : R) : ℕ → R
  | 0 => initial
  | t+1 => S * V (jetNumerator V S initial t) -
      (2*t : ℕ) * jetNumerator V S initial t * V S

/-- The chain rule on a chart says evaluating V(P) yields S times the
derivative of the evaluated P. The equality below proves the recurrence
for every t, including in positive characteristic. -/
theorem eval_jetNumerator [CommRing K] [Algebra F K] (ev : R →+* K) (D : Derivation F K K) (V : R → R)
    (S initial : R) (chain : ∀ p, ev (V p) = ev S * D (ev p)) (t : ℕ) :
    ev (jetNumerator V S initial t) = (ev S)^(2*t) * D^[t] (ev initial) := by
  induction t with
  | zero => simp [jetNumerator]
  | succ t ih =>
    simp only [jetNumerator, map_sub, map_mul, map_natCast, chain, ih, D.leibniz, D.leibniz_pow,
      smul_eq_mul, nsmul_eq_mul, Function.iterate_succ_apply']
    cases t with
    | zero => simp [pow_two, mul_assoc]
    | succ t =>
      rw [show 2 * (t+1) - 1 = 2*t+1 by omega,
        show 2 * (t+1+1) = 2*t+4 by omega, show 2*(t+1) = 2*t+2 by omega]
      simp only [pow_add, Nat.cast_add, Nat.cast_ofNat]
      ring

/-- The formula used by the decoder to recover the value of an arbitrary jet. -/
theorem recover_jet [Field K] [Algebra F K] (ev : R →+* K) (D : Derivation F K K) (V : R → R)
    (S initial : R) (hS : ev S ≠ 0) (chain : ∀ p, ev (V p) = ev S * D (ev p)) (t : ℕ) :
    ev (jetNumerator V S initial t) / (ev S)^(2*t) = D^[t] (ev initial) := by
  rw [eval_jetNumerator ev D V S initial chain, mul_div_cancel_left₀ _ (pow_ne_zero _ hS)]

end EllipticCodes
