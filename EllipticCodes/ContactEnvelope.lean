module

public import EllipticCodes.LocalInterpolation
public import EllipticCodes.Lattice

/-! Signed weighted-degree bounds on nonzero local interpolation coefficients,
placing every retained row inside the finite target set of Section 3. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial Finset
open scoped Pointwise

variable {F R σ : Type*} [Field F] [CommRing R] [Algebra F R] [Fintype σ]

def weightedDegree (v : σ → ℤ) (s : σ →₀ ℕ) : ℤ := ∑ i, v i * s i

private def Within (v : σ → ℤ) (b : ℤ) (P : MvPolynomial σ F) :=
  ∀ s ∈ P.support, weightedDegree v s ≤ b

private theorem weightedDegree_add (v : σ → ℤ) (s t : σ →₀ ℕ) :
    weightedDegree v (s+t) = weightedDegree v s + weightedDegree v t := by
  simp [weightedDegree, mul_add, sum_add_distrib]

private theorem within_const (v : σ → ℤ) (a : F) : Within v 0 (C a) := by
  intro s hs
  have : s = 0 := mem_singleton.mp (support_monomial_subset hs)
  simp [weightedDegree, this]

private theorem within_var (v : σ → ℤ) (i : σ) : Within v (v i) (X i : MvPolynomial σ F) := by
  classical
  intro s hs
  rw [support_X, mem_singleton] at hs
  subst s
  simp [weightedDegree, Finsupp.single_apply, mul_ite]

private theorem within_add {v : σ → ℤ} {b : ℤ} {P Q : MvPolynomial σ F}
    (hp : Within v b P) (hq : Within v b Q) : Within v b (P+Q) := by
  classical
  intro s hs
  exact (mem_union.mp (support_add hs)).elim (hp s) (hq s)

private theorem within_sub {v : σ → ℤ} {b : ℤ} {P Q : MvPolynomial σ F}
    (hp : Within v b P) (hq : Within v b Q) : Within v b (P-Q) := by
  rw [sub_eq_add_neg]
  apply within_add hp
  intro s hs
  exact hq s (by simpa [MvPolynomial.mem_support_iff] using hs)

private theorem within_mul {v : σ → ℤ} {a b : ℤ} {P Q : MvPolynomial σ F}
    (hp : Within v a P) (hq : Within v b Q) : Within v (a+b) (P*Q) := by
  classical
  intro s hs
  obtain ⟨j,hj,k,hk,rfl⟩ := mem_add.mp (support_mul P Q hs)
  rw [weightedDegree_add]
  exact add_le_add (hp _ hj) (hq _ hk)

private theorem within_pow {v : σ → ℤ} {a : ℤ} {P : MvPolynomial σ F}
    (hp : Within v a P) (n : ℕ) : Within v ((n:ℤ)*a) (P^n) := by
  induction n with
  | zero => simpa using within_const v (1 : F)
  | succ n ih => simpa [pow_succ, add_mul] using within_mul ih hp

private theorem within_prod {ι : Type*} (v : σ → ℤ) (s : Finset ι)
    (b : ι → ℤ) (P : ι → MvPolynomial σ F) (hp : ∀ i, Within v (b i) (P i)) :
    Within v (∑ i ∈ s, b i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using within_const v (1 : F)
  | insert i s hi ih => simpa [hi] using within_mul (hp i) ih

private theorem within_weight_zero {d : ℕ} (v : ContactVar d → ℤ) (ht : v none = -1)
    (he : v (some none) ≤ 1) (hj : ∀ i : Fin d, v (some (some i)) ≤ i.val+1)
    (w : F) : Within v 0 (contactSubst w 0) := by
  dsimp only [contactSubst, Fin.cases_zero]
  apply within_add
  · apply within_sub (within_const v w)
    classical
    intro s hs
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp (support_sum hs)
    have h := within_mul (within_const v (reverseFactor F (i.val+1)))
      (within_mul (within_pow (within_var v none) (i.val+1)) (within_var v (some (some i)))) s hi
    have := hj i
    simp only [ht, Nat.cast_add, Nat.cast_one, mul_neg_one, zero_add] at h
    omega
  · intro s hs
    have h := within_mul (within_var v none) (within_var v (some none)) s hs
    omega

/-- Under a signed weight assigning -1 to the uniformizer variable, only the
explicit higher-derivative factors contribute positively to the weighted degree. -/
theorem contact_column_weight {d : ℕ} (v : ContactVar d → ℤ) (ht : v none = -1)
    (he : v (some none) ≤ 1) (hj : ∀ i : Fin d, v (some (some i)) ≤ i.val+1)
    (D : Derivation F R R) (e : R →ₐ[F] F) (m : ℕ) (w : F) (a : R) (b : Fin (d+1) → ℕ)
    (s : ContactVar d →₀ ℕ) (hs : s ∈ (contactColumn D e m w a b).support) :
    weightedDegree v s ≤ ∑ i : Fin d, (b i.succ : ℤ)*v (some (some i)) := by
  have cf (P : Polynomial F) : Within v 0 (Polynomial.aeval (X none : ContactPoly d F) P) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact within_add hp hq
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      intro s hs
      have h := within_mul (within_const v a) (within_pow (within_var v none) n) s hs
      simp [ht] at h
      omega
  let wt : Fin (d+1) → ℤ := Fin.cases 0 (fun i => v (some (some i)))
  have hx (j : Fin (d+1)) : Within v (wt j) (contactSubst w j) :=
    Fin.cases (within_weight_zero v ht he hj w) (fun i => within_var v _) j
  have prod := within_prod v univ _ _ fun i => within_pow (hx i) (b i)
  have h := within_mul (cf (jetPolynomial D e m a)) prod s hs
  simpa [Fin.sum_univ_succ, wt] using h

noncomputable def highPart {h : ℕ} (s : ContactVar (h+1) →₀ ℕ) : Fin h → ℕ :=
  fun i => s (some (some i.succ))

private def lowWeight (h : ℕ) : ContactVar (h+1) → ℤ :=
  Option.elim' (-1) (Option.elim' 0 (Fin.cases 1 fun _ => 0))

private def highWeight (h : ℕ) : ContactVar (h+1) → ℤ :=
  Option.elim' (-1) (Option.elim' 0 fun i => (i.val : ℤ))

theorem column_envelope {h : ℕ} (D : Derivation F R R) (e : R →ₐ[F] F) (m : ℕ)
    (w : F) (a : R) (b : Fin ((h+1)+1) → ℕ) (s : ContactVar (h+1) →₀ ℕ)
    (hs : s ∈ (contactColumn D e m w a b).support) :
    s (some (some 0)) ≤ b (0 : Fin (h+1)).succ + s none ∧
    Lattice.weight (highPart s) ≤ Lattice.weight (fun j : Fin h => b j.succ.succ) + s none := by
  have hl := contact_column_weight (lowWeight h) rfl (show (0 : ℤ) ≤ 1 by decide)
    (fun i => Fin.cases (by simp [lowWeight]) (fun j => by dsimp [lowWeight]; omega) i) D e m w a b s hs
  have hh := contact_column_weight (highWeight h) rfl (show (0 : ℤ) ≤ 1 by decide)
    (fun i => by dsimp [highWeight]; omega) D e m w a b s hs
  simp [weightedDegree, Fintype.sum_option, Fin.sum_univ_succ, lowWeight] at hl
  constructor
  · simpa [add_comm] using (show s (some (some 0)) ≤ s none + b 1 by exact_mod_cast hl)
  · simp only [weightedDegree, Fintype.sum_option, Fin.sum_univ_succ, highWeight, Option.elim',
      Fin.val_zero, Nat.cast_zero, zero_mul, neg_one_mul, zero_add, Fin.val_succ,
      Nat.cast_add, Nat.cast_one, mul_zero] at hh
    unfold Lattice.weight highPart
    zify
    simp only [mul_comm] at hh ⊢
    linarith only [hh]

end EllipticCodes
