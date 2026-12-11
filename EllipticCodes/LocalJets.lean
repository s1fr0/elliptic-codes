module

public import EllipticCodes.Taylor
public import EllipticCodes.Curve

/-! The truncated Hasse–Taylor homomorphism of a differential algebra at
a rational point, including truncation length equal to the characteristic. -/

@[expose] public section

namespace EllipticCodes

open Polynomial Finset
open scoped Polynomial

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R]

noncomputable def localCoefficient (D : Derivation F R R) (e : R →ₐ[F] F) (a : R) (j : ℕ) : F :=
  e (D^[j] a) / j.factorial

theorem localCoefficient_mul {p n : ℕ} [CharP F p] (D : Derivation F R R) (e : R →ₐ[F] F)
    (hn : n < p) (a b : R) :
    localCoefficient D e (a*b) n =
      ∑ j ∈ range (n+1), localCoefficient D e a (n-j) * localCoefficient D e b j := by
  simp only [localCoefficient, iterate_leibniz, map_sum, map_nsmul, map_mul, sum_div]
  apply sum_congr rfl
  intro j hj
  have h : j ≤ n := by simpa using hj
  have fact : (n.choose j : F) * (j.factorial : F) * ((n-j).factorial : F) = n.factorial := by
    simpa using congrArg (Nat.castRingHom F) (Nat.choose_mul_factorial_mul_factorial h)
  have n0 := factorial_cast_nonzero (K := F) hn
  have j0 := factorial_cast_nonzero (K := F) (h.trans_lt hn)
  have nj0 := factorial_cast_nonzero (K := F) ((Nat.sub_le n j).trans_lt hn)
  rw [nsmul_eq_mul]
  field_simp
  rw [← fact]
  ring

noncomputable def jetPolynomial (D : Derivation F R R) (e : R →ₐ[F] F)
    (m : ℕ) (a : R) : F[X] :=
  ∑ j ∈ range m, monomial j (localCoefficient D e a j)

theorem coeff_jetPolynomial (D : Derivation F R R) (e : R →ₐ[F] F)
    {m j : ℕ} (hj : j < m) (a : R) :
    (jetPolynomial D e m a).coeff j = localCoefficient D e a j := by
  simp [jetPolynomial, coeff_monomial, Finsupp.single_apply, hj]

abbrev JetRing (F : Type*) [Field F] (m : ℕ) := AdjoinRoot ((X : F[X])^m)

private theorem equalJets {m : ℕ} {a b : F[X]}
    (h : ∀ j < m, a.coeff j = b.coeff j) :
    AdjoinRoot.mk ((X : F[X])^m) a = AdjoinRoot.mk ((X : F[X])^m) b :=
  AdjoinRoot.mk_eq_mk.mpr (X_pow_dvd_iff.mpr fun j hj => by simp [h j hj])

noncomputable def localJet {p : ℕ} [CharP F p] (D : Derivation F R R) (e : R →ₐ[F] F)
    (m : ℕ) (hm : m ≤ p) : R →ₐ[F] JetRing F m where
  toFun := fun a => AdjoinRoot.mk _ (jetPolynomial D e m a)
  map_one' := by
    rw [← map_one (AdjoinRoot.mk ((X : F[X])^m))]
    apply equalJets
    intro j hj
    rw [coeff_jetPolynomial D e hj]
    cases j with
    | zero => simp [localCoefficient]
    | succ j =>
      simp [localCoefficient, Function.iterate_succ_apply, Function.iterate_fixed (map_zero D),
        Polynomial.coeff_one]
  map_zero' := by
    rw [← map_zero (AdjoinRoot.mk ((X : F[X])^m))]
    apply equalJets
    intro j hj
    simp [coeff_jetPolynomial D e hj, localCoefficient, Function.iterate_fixed (map_zero D)]
  map_add' a b := by
    rw [← map_add]
    apply equalJets
    intro j hj
    simp only [coeff_add, coeff_jetPolynomial D e hj, localCoefficient]
    have h : D^[j] (a+b) = D^[j] a + D^[j] b := by
      induction j with
      | zero => rfl
      | succ j ih => simp only [Function.iterate_succ_apply', ih (by omega), map_add]
    rw [h, map_add, add_div]
  map_mul' a b := by
    rw [← map_mul]
    apply equalJets
    intro j hj
    rw [coeff_jetPolynomial D e hj, localCoefficient_mul D e (hj.trans_le hm), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← sum_range_reflect]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ j := by simpa using hi
    simp [coeff_jetPolynomial D e (hi'.trans_lt hj),
      coeff_jetPolynomial D e ((Nat.sub_le j i).trans_lt hj), Nat.sub_sub_self hi']
  commutes' c := by
    change AdjoinRoot.mk _ _ = AdjoinRoot.mk _ (C c)
    apply equalJets
    intro j hj
    rw [coeff_jetPolynomial D e hj]
    cases j with
    | zero => simp [localCoefficient]
    | succ j =>
      simp [localCoefficient, Function.iterate_succ_apply, Function.iterate_fixed (map_zero D)]

theorem dimension_jetRing (m : ℕ) : Module.finrank F (JetRing F m) = m := by
  change Module.finrank F (F[X] ⧸ Ideal.span {(X : F[X])^m}) = m
  simp [finrank_quotient_span_eq_natDegree]

/-- Change of uniformizer modulo any power of the parameter. -/
theorem change_uniformizer (v g : F[X]) (unit : v.eval 0 ≠ 0) (m : ℕ) :
    ∃ h : F[X], X^m ∣ g - h.comp (X*v) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨h, r, hr⟩ := ih
    let c := r.eval 0 / (v.eval 0)^t
    have div : X ∣ r - C c * v^t := X_dvd_iff.mpr (by
      rw [coeff_zero_eq_eval_zero]
      simp [c, unit])
    obtain ⟨s, hs⟩ := div
    refine ⟨h + C c * X^t, s, ?_⟩
    simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp, mul_pow]
    calc
      _ = (g - h.comp (X*v)) - X^t * (C c * v^t) := by ring
      _ = X^t * (r - C c * v^t) := by rw [hr]; ring
      _ = X^(t+1) * s := by rw [hs, pow_succ]; ring

/-- At a point admitting a uniformizer with nonzero first derivative, every
jet is the Taylor expansion of a regular function. -/
theorem localJet_surjective {p m : ℕ} [CharP F p] (D : Derivation F R R) (e : R →ₐ[F] F)
    (hm : m ≤ p) (hm' : 1 < m) (u : R) (hu : e u = 0) (smooth : e (D u) ≠ 0) :
    Function.Surjective (localJet D e m hm) := by
  let P := jetPolynomial D e m u
  have hd : X ∣ P := X_dvd_iff.mpr (by
    simp [P, coeff_jetPolynomial D e (by omega : 0 < m), localCoefficient, hu])
  obtain ⟨v, hv⟩ := hd
  have linear : P.coeff 1 = e (D u) := by
    simp [P, coeff_jetPolynomial D e hm', localCoefficient]
  rw [hv, show 1 = 0 + 1 by rfl, coeff_X_mul, coeff_zero_eq_eval_zero] at linear
  intro target
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective target
  obtain ⟨h, hh⟩ := change_uniformizer v g (linear.trans_ne smooth) m
  refine ⟨aeval u h, ?_⟩
  rw [← aeval_algHom_apply]
  change aeval (AdjoinRoot.mk _ P) h = _
  rw [hv, ← AdjoinRoot.aeval_eq, ← aeval_comp, AdjoinRoot.aeval_eq]
  exact (AdjoinRoot.mk_eq_mk.mpr hh).symm

theorem localJet_pow_zero {p m : ℕ} [CharP F p] (D : Derivation F R R) (e : R →ₐ[F] F)
    (hm : m ≤ p) (hm' : 0 < m) {a : R} (ha : e a = 0) :
    (localJet D e m hm a)^m = 0 := by
  have div : X ∣ jetPolynomial D e m a := X_dvd_iff.mpr (by
    simp [coeff_jetPolynomial D e hm', localCoefficient, ha])
  change (AdjoinRoot.mk _ _)^m = 0
  rw [← map_pow, AdjoinRoot.mk_eq_zero]
  exact pow_dvd_pow_of_dvd div m

/-- Independent Taylor data at finitely many distinct smooth rational points
can be prescribed simultaneously over the ground field. -/
theorem jointJet_surjective {ι : Type*} [Fintype ι] {p m : ℕ} [CharP F p]
    (D : Derivation F R R) (e : ι → R →ₐ[F] F) (distinct : Function.Injective e)
    (hm : m ≤ p) (hm' : 1 < m) (smooth : ∀ i, ∃ u : R, e i u = 0 ∧ e i (D u) ≠ 0) :
    Function.Surjective (AlgHom.pi fun i => localJet D (e i) m hm) := by
  classical
  let φ := fun i => localJet D (e i) m hm
  let I := fun i => RingHom.ker (φ i).toRingHom
  have cop : ∀ i j, i ≠ j → IsCoprime (I i) (I j) := by
    intro i j hij
    obtain ⟨b, hb⟩ : ∃ b : R, e i b ≠ e j b := by
      by_contra! h
      exact hij (distinct (AlgHom.ext h))
    let a := algebraMap F R ((e j b - e i b)⁻¹) * (b - algebraMap F R (e i b))
    have hi : e i a = 0 := by simp [a]
    have hj : e j (1-a) = 0 := by simp [a, sub_ne_zero.mpr hb.symm]
    have bez : IsCoprime a (1-a) := ⟨1, 1, by ring⟩
    obtain ⟨c, d, sum⟩ := (show IsCoprime (a^m) ((1-a)^m) from bez.pow)
    apply Ideal.isCoprime_iff_exists.mpr
    refine ⟨c*a^m, ?_, d*(1-a)^m, ?_, sum⟩
    · change φ i (c*a^m) = 0
      rw [map_mul, map_pow, localJet_pow_zero D (e i) hm (by omega) hi, mul_zero]
    · change φ j (d*(1-a)^m) = 0
      rw [map_mul, map_pow, localJet_pow_zero D (e j) hm (by omega) hj, mul_zero]
  intro t
  have pre (i : ι) : ∃ b : R, φ i b = t i := by
    obtain ⟨u, hu, du⟩ := smooth i
    exact localJet_surjective D (e i) hm hm' u hu du (t i)
  choose b hb using pre
  obtain ⟨c, hc⟩ := Ideal.quotientInfToPiQuotient_surj (I := I) (fun {i j} h => cop i j h)
    (fun i => Ideal.Quotient.mk (I i) (b i))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨a, funext fun i => ?_⟩
  have eq : Ideal.Quotient.mk (I i) a = Ideal.Quotient.mk (I i) (b i) := congrFun hc i
  have diff : φ i (a-b i) = 0 := Ideal.Quotient.eq.mp eq
  simpa [map_sub, sub_eq_zero, hb] using diff

/-- Multiplicity zero bound on distinct rational affine points for a derivation
that is nonvanishing at each point. -/
theorem elliptic_jet_bound {ι : Type*} [Fintype ι] {p m : ℕ} [CharP F p]
    (W : WeierstrassCurve.Affine F) (D : Derivation F W.CoordinateRing W.CoordinateRing)
    (P : ι → {xy : F × F // W.Equation xy.1 xy.2}) (distinct : Function.Injective P)
    (hm : m ≤ p) (hm' : 1 < m)
    (regular : ∀ i, ∃ u, pointEval W (P i) u = 0 ∧ pointEval W (P i) (D u) ≠ 0)
    {f : W.CoordinateRing} (hf : f ≠ 0)
    (vanishes : ∀ i j, j < m → pointEval W (P i) (D^[j] f) = 0) :
    Fintype.card ι * m ≤ (Algebra.norm F[X] f).natDegree := by
  let e := fun i => pointEval W (P i)
  let jet := AlgHom.pi fun i => localJet D (e i) m hm
  have surj := jointJet_surjective D e ((pointEval_injective W).comp distinct) hm hm' regular
  have zero : jet f = 0 := by
    funext i
    change AdjoinRoot.mk ((X : F[X])^m) (jetPolynomial D (e i) m f) = 0
    apply AdjoinRoot.mk_eq_zero.mpr
    apply X_pow_dvd_iff.mpr
    intro j hj
    simp [coeff_jetPolynomial D (e i) hj, localCoefficient, e, vanishes i j hj]
  let : Module.Finite F (JetRing F m) := Module.Finite.of_basis
    (AdjoinRoot.powerBasis' ((monic_X (R := F)).pow m)).basis
  simpa [dimension_jetRing] using jet_zero_bound W jet surj hf zero

/-- Evaluating the reverse Taylor combination on a low-order jet gives the
constant value at the center modulo the next power of the parameter. -/
theorem reverseTaylor_remainder {p m d : ℕ} [CharP F p]
    (D : Derivation F R R) (e : R →ₐ[F] F) (f : R) (hd : d < m) (hm : m ≤ p) :
    X^(d+1) ∣ (∑ j ∈ range (d+1), C ((-1 : F)^j / j.factorial) *
      (X^j * jetPolynomial D e m (D^[j] f))) - C (e f) := by
  apply X_pow_dvd_iff.mpr
  intro s hs
  rw [coeff_sub, sub_eq_zero, finsetSum_coeff]
  let term (j : ℕ) := (C ((-1 : F)^j / j.factorial) *
    (X^j * jetPolynomial D e m (D^[j] f))).coeff s
  change ∑ j ∈ range (d+1), term j = _
  rw [← sum_subset (Finset.range_mono (by omega : s+1 ≤ d+1))
    (fun j _ hj => by
      have lt : s < j := by simpa using hj
      simp [term, coeff_C_mul, coeff_X_pow_mul', lt.not_ge])]
  cases s with
  | zero => simp [term, coeff_jetPolynomial D e (by omega : 0 < m), localCoefficient]
  | succ r =>
    rw [coeff_C_succ]
    convert reverse_taylor_evaluated (D : R → R) e f (by omega : 0 < r+1)
      (by omega : r+1 < p) using 1
    apply sum_congr rfl
    intro j hj
    have le : j ≤ r+1 := by simpa using hj
    rw [show term j = _ from coeff_C_mul _, coeff_X_pow_mul', ite_eq_left le,
      coeff_jetPolynomial D e (by omega)]
    simp only [localCoefficient, div_mul_div_comm]

end EllipticCodes
