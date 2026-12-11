module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.Ring

/-! Dimension counts for the interpolation kernel and specialization on a line. -/

@[expose] public section

namespace EllipticCodes

open Module Polynomial
open scoped Polynomial

/-- The local target envelope from Section 3. The bound is uniform in the
field of coefficients. The higher-jet weight has already restricted the
last coordinate to the finite index type H. -/
theorem contact_target_card {H : Type*} [Fintype H] (d : ℕ)
    (rows : Finset (ℕ × ℕ × ℕ × H))
    (retained : ∀ e ∈ rows, e.1 + d*e.2.1 < d^3 ∧ e.2.2.1 < 2*d^3) :
    rows.card ≤ 2*d^8*Fintype.card H := by
  classical
  have bounds (e) (he : e ∈ rows) : e.1 < d^3 ∧ e.2.1 < d^2 ∧ e.2.2.1 < 2*d^3 := by
    obtain ⟨h, hb⟩ := retained e he
    have hv : d*e.2.1 < d*d^2 := (Nat.le_add_left _ _).trans_lt h |>.trans_eq (by ring)
    exact ⟨(Nat.le_add_right _ _).trans_lt h, Nat.lt_of_mul_lt_mul_left hv, hb⟩
  let pack (e : rows) : Fin (d^3) × Fin (d^2) × Fin (2*d^3) × H :=
    (⟨e.val.1, (bounds _ e.property).1⟩, ⟨e.val.2.1, (bounds _ e.property).2.1⟩,
     ⟨e.val.2.2.1, (bounds _ e.property).2.2⟩, e.val.2.2.2)
  have inj : Function.Injective pack := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun e : Fin (d^3) × Fin (d^2) × Fin (2*d^3) × H =>
      ((e.1 : ℕ), (e.2.1 : ℕ), (e.2.2.1 : ℕ), e.2.2.2)) h
  have count := Fintype.card_le_of_injective pack inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at count
  exact count.trans_eq (by ring)

/-- Constructive dimension inequality for a challenge polynomial of degree B. -/
theorem line_unknowns_exceed_constraints (N R B : ℕ) (surplus : 2*R < N) :
    (2*B+1)*R < (B+1)*N := by
  calc
    (2*B+1)*R ≤ (B+1)*(2*R) := by
      rw [show (B+1)*(2*R) = (2*B+1)*R+R by ring]
      omega
    _ < (B+1)*N := Nat.mul_lt_mul_of_pos_left surplus (by omega)

/-- The simultaneous interpolation system admits a nonzero solution once
its coefficient dimension exceeds the sum of the local target dimensions. -/
theorem interpolation_kernel {F M ι : Type*} [Field F] [Fintype ι] [AddCommGroup M] [Module F M]
    [Module.Finite F M] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    [∀ i, Module.Finite F (V i)] (constraints : M →ₗ[F] (∀ i, V i))
    (surplus : ∑ i, finrank F (V i) < finrank F M) :
    ∃ c : M, c ≠ 0 ∧ constraints c = 0 := by
  have hker : LinearMap.ker constraints ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    (by simpa [finrank_pi_fintype] using surplus)
  obtain ⟨c, hc, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨c, hn, hc⟩

/-- A primitive coefficient tuple stays nonzero at every challenge, including
challenges in an extension field. Its Bézout identity is a finite certificate. -/
theorem primitive_specializes {F K ι : Type*} [Field F] [Field K] [Algebra F K] [Fintype ι]
    (c a : ι → F[X]) (primitive : ∑ i, a i * c i = 1) (z : K) :
    ∃ i, aeval z (c i) ≠ 0 := by
  by_contra! h
  have eq := congrArg (aeval z : F[X] →ₐ[F] K) primitive
  simp [map_sum, h] at eq

/-- Divide all polynomial coefficients by a common generator. The resulting
tuple has a Bézout certificate and its entries do not increase in degree. -/
theorem primitive_coefficients {F ι : Type*} [Field F] [Fintype ι]
    (c : ι → F[X]) (nonzero : ∃ i, c i ≠ 0) :
    ∃ (g : F[X]) (b a : ι → F[X]), g ≠ 0 ∧
      (∀ i, c i = g*b i) ∧ (∑ i, a i*b i = 1) ∧ ∀ i, (b i).natDegree ≤ (c i).natDegree := by
  classical
  let I := Ideal.span (Set.range c)
  let g := Submodule.IsPrincipal.generator I
  have dvd (i : ι) : g ∣ c i := by
    apply Ideal.mem_span_singleton.mp
    unfold g
    rw [Ideal.span_singleton_generator]
    exact Ideal.subset_span (Set.mem_range_self i)
  choose b hb using dvd
  obtain ⟨i, hi⟩ := nonzero
  have hg : g ≠ 0 := by
    intro hz
    exact hi ((hb i).trans (by simp [hz]))
  have hgI : g ∈ I := Submodule.IsPrincipal.generator_mem I
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hgI
  refine ⟨g, b, a, hg, hb, ?_, ?_⟩
  · apply mul_left_cancel₀ hg
    rw [Finset.mul_sum, mul_one]
    calc
      ∑ i, g*(a i*b i) = ∑ i, a i*c i := Finset.sum_congr rfl fun i _ => by rw [hb i]; ring
      _ = _ := ha
  · intro j
    by_cases z : b j = 0
    · simp [z]
    · rw [hb j, Polynomial.natDegree_mul hg z]
      omega

end EllipticCodes
