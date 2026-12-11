module

public import EllipticCodes.Reconstruction
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Implicit differentiation over a differential coefficient field. The
first-order dual-number evaluation also defines the symbolic operator L₀. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial

variable {F K σ : Type*} [Field F] [CommRing K] [Algebra F K]

noncomputable def coefficientTangent (D : Derivation F K K) : K →+* DualNumber (MvPolynomial σ K) where
  toFun c := ⟨C c, C (D c)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · exact map_add _ a b
    · change C (D (a+b)) = C (D a) + C (D b)
      rw [map_add, map_add]
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul _ a b
    · change C (D (a*b)) = C a * C (D b) + C (D a) * C b
      simp [Derivation.leibniz, smul_eq_mul, mul_comm]

noncomputable def tangentEvaluation (D : Derivation F K K) (shift : σ → MvPolynomial σ K) :
    MvPolynomial σ K →+* DualNumber (MvPolynomial σ K) :=
  eval₂Hom (coefficientTangent D) fun i => ⟨X i, shift i⟩

private theorem tangent_C (D : Derivation F K K) (s : σ → MvPolynomial σ K) (c : K) :
    tangentEvaluation D s (C c) = coefficientTangent D c :=
  MvPolynomial.eval₂Hom_C (coefficientTangent D) (fun j => (⟨X j,s j⟩ : DualNumber _)) c

private theorem tangent_X (D : Derivation F K K) (s : σ → MvPolynomial σ K) (i : σ) :
    tangentEvaluation D s (X i) = (⟨X i,s i⟩ : DualNumber _) :=
  MvPolynomial.eval₂Hom_X' (coefficientTangent D) (fun j => (⟨X j,s j⟩ : DualNumber _)) i

private theorem tangent_fst (D : Derivation F K K) (shift : σ → MvPolynomial σ K)
    (a : MvPolynomial σ K) : (tangentEvaluation D shift a).fst = a := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [tangent_C]; rfl
  | add a b ha hb => simpa [map_add] using congrArg₂ (·+·) ha hb
  | mul_X a i ha => rw [map_mul, TrivSqZeroExt.fst_mul, ha, tangent_X]; rfl

noncomputable def jetOperator (D : Derivation F K K) (shift : σ → MvPolynomial σ K)
    (a : MvPolynomial σ K) : MvPolynomial σ K :=
  (tangentEvaluation D shift a).snd

private theorem jetOperator_mul (D : Derivation F K K) (s : σ → MvPolynomial σ K)
    (a b : MvPolynomial σ K) : jetOperator D s (a*b) =
      a * jetOperator D s b + b * jetOperator D s a := by
  simp [jetOperator, TrivSqZeroExt.snd_mul, tangent_fst, smul_eq_mul, mul_comm]

/-- A shift with linear jet coordinates preserves the ordinary jet-degree bound. -/
theorem jetOperator_degree [IsDomain K] (D : Derivation F K K) (s : σ → MvPolynomial σ K)
    (linear : ∀ i, (s i).totalDegree ≤ 1) (P : MvPolynomial σ K) :
    (jetOperator D s P).totalDegree ≤ P.totalDegree := by
  classical
  have mono : ∀ a (c : K), (jetOperator D s (monomial a c)).totalDegree ≤
      (monomial a c : MvPolynomial σ K).totalDegree := by
    apply MvPolynomial.induction_on_monomial (motive := fun p => (jetOperator D s p).totalDegree ≤ p.totalDegree)
    · intro c
      have h : jetOperator D s (C c) = C (D c) := by rw [jetOperator, tangent_C]; rfl
      simp [h]
    · intro p i ih
      by_cases hp : p = 0
      · simp [hp, jetOperator]
      have hx : jetOperator D s (X i) = s i := by rw [jetOperator, tangent_X]; rfl
      rw [jetOperator_mul, hx, totalDegree_mul_of_isDomain hp (X_ne_zero i), totalDegree_X]
      apply (totalDegree_add ..).trans
      apply max_le
      · exact (totalDegree_mul ..).trans (Nat.add_le_add_left (linear i) _)
      · simpa [add_comm] using (totalDegree_mul (X i) (jetOperator D s p)).trans
          (Nat.add_le_add_left ih _)
  have add (l : Finset (σ →₀ ℕ)) (f : (σ →₀ ℕ) → MvPolynomial σ K) :
      jetOperator D s (∑ a ∈ l, f a) = ∑ a ∈ l, jetOperator D s (f a) := by
    induction l using Finset.induction_on with
    | empty => simp [jetOperator]
    | insert a l ha ih =>
      simpa only [Finset.sum_insert ha, jetOperator, map_add, TrivSqZeroExt.snd_add]
        using congrArg ((jetOperator D s (f a)) + ·) ih
  conv_lhs => rw [P.as_sum, add]
  apply totalDegree_finsetSum_le
  intro a ha
  exact (mono _ _).trans ((totalDegree_monomial_le ..).trans (le_totalDegree ha))

/-- The total derivative of a polynomial is its symbolic derivative plus
the missing velocity in the distinguished jet variable. -/
theorem chain_rule_with_last [DecidableEq σ] (D : Derivation F K K)
    (s : σ → MvPolynomial σ K) (u : σ → K) (i : σ) (v : K)
    (velocity : ∀ j, D (u j) = eval u (s j) + (if i = j then v else 0)) (a : MvPolynomial σ K) :
    D (eval u a) = eval u (jetOperator D s a) + v * eval u (pderiv i a) := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    have h : jetOperator D s (C c) = C (D c) := by rw [jetOperator, tangent_C]; rfl
    simp [h]
  | add a b ha hb =>
    simp only [map_add, jetOperator, TrivSqZeroExt.snd_add] at ha hb ⊢
    rw [ha, hb, mul_add]; abel
  | mul_X a j ha =>
    have hx : jetOperator D s (X j) = s j := by rw [jetOperator, tangent_X]; rfl
    simp only [map_mul, eval_X, Derivation.leibniz, smul_eq_mul, ha, velocity j,
      jetOperator_mul, hx, map_add, pderiv_X]
    split <;> simp_all <;> ring

/-- On a solution of the stage equation, clearing its separant gives the
chart chain rule required by the reconstruction recurrence. -/
theorem implicit_chain_rule [DecidableEq σ] (D : Derivation F K K)
    (s : σ → MvPolynomial σ K) (u : σ → K) (i : σ) (v : K)
    (velocity : ∀ j, D (u j) = eval u (s j) + (if i = j then v else 0))
    (T : MvPolynomial σ K) (solution : eval u T = 0) (a : MvPolynomial σ K) :
    eval u (pderiv i T * jetOperator D s a - jetOperator D s T * pderiv i a) =
      eval u (pderiv i T) * D (eval u a) := by
  have ht := chain_rule_with_last D s u i v velocity T
  rw [solution, map_zero] at ht
  have h : eval u (jetOperator D s T) = -(v * eval u (pderiv i T)) := by
    exact eq_neg_of_add_eq_zero_left ht.symm
  rw [map_sub, map_mul, map_mul, h, chain_rule_with_last D s u i v velocity]
  ring

end EllipticCodes
