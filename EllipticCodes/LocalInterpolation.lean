module

public import EllipticCodes.Contact

/-! Local interpolation columns and their specialization on matching symbols.
The jet variables carry ordinary derivatives. The factorials and signs in the
reverse Taylor formula are placed in the substitution for the zeroth jet. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial Finset
open scoped Polynomial

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R]

abbrev ContactVar (d : ℕ) := Option (Option (Fin d))
abbrev ContactPoly (d : ℕ) (F : Type*) [Field F] := MvPolynomial (ContactVar d) F

noncomputable def reverseFactor (F : Type*) [Field F] (j : ℕ) : F := (-1 : F)^j / j.factorial

noncomputable def contactSubst {d : ℕ} (w : F) : Fin (d+1) → ContactPoly d F :=
  Fin.cases (C w - (∑ j : Fin d, C (reverseFactor F (j.val+1)) *
      (X none ^ (j.val+1) * X (some (some j)))) + X none * X (some none))
    (fun j => X (some (some j)))

noncomputable def contactColumn (D : Derivation F R R) (e : R →ₐ[F] F)
    (m : ℕ) {d : ℕ} (w : F) (a : R) (b : Fin (d+1) → ℕ) : ContactPoly d F :=
  Polynomial.aeval (X none) (jetPolynomial D e m a) * ∏ j, contactSubst w j ^ b j

noncomputable def specializeColumn (D : Derivation F R R) {d : ℕ} (f a : R)
    (b : Fin (d+1) → ℕ) : R := a * ∏ j, (D^[j.val] f) ^ b j

private theorem jet_remainder {p m d : ℕ} [CharP F p] (D : Derivation F R R)
    (e : R →ₐ[F] F) (f : R) (hd : d < m) (hm : m ≤ p) :
    let J := localJet D e m hm
    let t := AdjoinRoot.root ((Polynomial.X : Polynomial F)^m)
    ∃ v : JetRing F m, J f = algebraMap F _ (e f) -
      (∑ j : Fin d, algebraMap F _ (reverseFactor F (j.val+1)) *
        (t^(j.val+1) * J (D^[j.val+1] f))) + t^(d+1)*v := by
  obtain ⟨b, hb⟩ := reverseTaylor_remainder D e f hd hm
  let M := AdjoinRoot.mk ((Polynomial.X : Polynomial F)^m)
  refine ⟨M b, ?_⟩
  have h := congrArg M hb
  rw [Finset.sum_range_succ'] at h
  simp only [map_sub, map_add, map_sum, map_mul, map_pow, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, Polynomial.C_1, one_mul, Function.iterate_zero,
    id_eq] at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  change (∑ j : Fin d, algebraMap F _ (reverseFactor F (j.val+1)) *
    (AdjoinRoot.root _ ^ (j.val+1) * localJet D e m hm (D^[j.val+1] f))) +
    localJet D e m hm f - algebraMap F _ (e f) = AdjoinRoot.root _ ^ (d+1)* M b at h
  linear_combination h

/-- One choice of local parameters works simultaneously for all interpolation columns. -/
theorem contact_columns_specialize {p m d : ℕ} [CharP F p] (D : Derivation F R R)
    (e : R →ₐ[F] F) (f : R) (hd : d < m) (hm : m ≤ p) :
    ∃ (u : ContactVar d → JetRing F m) (v : JetRing F m),
      (u none)^m = 0 ∧ u (some none) = (u none)^d*v ∧
      ∀ a b, aeval u (contactColumn D e m (e f) a b) =
        localJet D e m hm (specializeColumn D f a b) := by
  let t := AdjoinRoot.root ((Polynomial.X : Polynomial F)^m)
  let J := localJet D e m hm
  obtain ⟨v, hv⟩ := jet_remainder D e f hd hm
  let u : ContactVar d → JetRing F m :=
    Option.elim' t (Option.elim' (t^d*v) fun j => J (D^[j.val+1] f))
  refine ⟨u, v, ?_, rfl, ?_⟩
  · change (AdjoinRoot.mk _ Polynomial.X)^m = 0
    rw [← map_pow, AdjoinRoot.mk_eq_zero]
  · have sub (j : Fin (d+1)) : aeval u (contactSubst (e f) j) = J (D^[j.val] f) := by
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [contactSubst, Fin.cases_zero, map_add, map_sub, map_sum, map_mul, map_pow,
          aeval_C, aeval_X, Fin.val_zero, Function.iterate_zero, id_eq]
        change _ - _ + t*(t^d*v) = J f
        rw [← mul_assoc, ← pow_succ']
        exact hv.symm
      · simp [contactSubst, u]
    intro a b
    have coeff (P : Polynomial F) : aeval u (Polynomial.aeval (X none : ContactPoly d F) P) =
        AdjoinRoot.mk ((Polynomial.X : Polynomial F)^m) P := by
      rw [← Polynomial.aeval_algHom_apply, aeval_X]
      exact AdjoinRoot.aeval_eq P
    simp only [contactColumn, map_mul, map_prod, map_pow, coeff, sub, specializeColumn]
    rfl

/-- Any kernel vector of the truncated local substitution system specializes
to a curve function vanishing to order at least m. -/
theorem interpolated_jet_vanishes {p m d : ℕ} [CharP F p] {ι : Type*} [Fintype ι]
    (D : Derivation F R R) (e : R →ₐ[F] F) (f : R) (hd : d < m) (hm : m ≤ p)
    (c : ι → F) (a : ι → R) (b : ι → Fin (d+1) → ℕ)
    (constraints : ∀ s ∈ (∑ i, c i • contactColumn D e m (e f) (a i) (b i)).support,
      m ≤ s none + d*s (some none)) :
    localJet D e m hm (∑ i, c i • specializeColumn D f (a i) (b i)) = 0 := by
  obtain ⟨u,v,hn,hr,hc⟩ := contact_columns_specialize D e f hd hm
  have eq := weighted_contact m d (none : ContactVar d) (some none) (by simp)
    _ u v hn hr constraints
  simpa only [map_sum, map_smul, hc] using eq

end EllipticCodes
