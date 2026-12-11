module

public import EllipticCodes.InvariantDifferential
public import EllipticCodes.Erasure
public import Mathlib.RingTheory.Polynomial.DegreeLT

/-! The full pole-order message space, its dimension, and injectivity of the
truncated jet at any smooth rational point. -/

@[expose] public section

namespace EllipticCodes

open Polynomial WeierstrassCurve.Affine
open scoped Polynomial Polynomial.Bivariate

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

abbrev Message (F : Type*) [Field F] (k : ℕ) :=
  degreeLT F (k/2+1) × degreeLT F ((k-1)/2)

theorem message_dimension {k : ℕ} (hk : 0 < k) : Module.finrank F (Message F k) = k := by
  rw [Module.finrank_eq_card_basis (degreeLT.basisProd F (k/2+1) ((k-1)/2)), Fintype.card_fin]
  omega

noncomputable def messageFunction (k : ℕ) : Message F k →ₗ[F] W.CoordinateRing where
  toFun a := (a.1 : F[X]) • (1 : W.CoordinateRing) + (a.2 : F[X]) • CoordinateRing.mk W Y
  map_add' a b := by simp [add_smul]; abel
  map_smul' c a := by simp [smul_add, smul_assoc]

theorem messageFunction_injective (k : ℕ) : Function.Injective (messageFunction W k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  obtain ⟨hp, hq⟩ := CoordinateRing.smul_basis_eq_zero h
  exact Prod.ext (Subtype.ext hp) (Subtype.ext hq)

private theorem leftDegree {k : ℕ} (a : F[X]) :
    2 • a.degree ≤ k ↔ a ∈ degreeLT F (k/2+1) := by
  rw [mem_degreeLT]
  by_cases h : a = 0
  · simp [h]
  rw [degree_eq_natDegree h, two_nsmul]
  norm_cast
  omega

private theorem rightDegree {k : ℕ} (a : F[X]) :
    2 • a.degree + 3 ≤ k ↔ a ∈ degreeLT F ((k-1)/2) := by
  rw [mem_degreeLT]
  by_cases h : a = 0
  · simp [h]
  rw [degree_eq_natDegree h, two_nsmul]
  norm_cast
  omega

theorem messageFunction_range (k : ℕ) (f : W.CoordinateRing) :
    (∃ a, messageFunction W k a = f) ↔ PoleBound W k f := by
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    apply (poleBound_normalForm W k a b).mpr
    exact ⟨(leftDegree _).mpr a.property, (rightDegree _).mpr b.property⟩
  · obtain ⟨a,b,rfl⟩ := CoordinateRing.exists_smul_basis_eq f
    intro h
    have h' := (poleBound_normalForm W k a b).mp h
    exact ⟨(⟨a, (leftDegree _).mp h'.1⟩, ⟨b, (rightDegree _).mp h'.2⟩), rfl⟩

noncomputable def messageJet {p : ℕ} [CharP F p] (k : ℕ) (hk : k < p)
    (P : {xy : F × F // W.Equation xy.1 xy.2}) :
    Message F k →ₗ[F] JetRing F (k+1) :=
  (localJet (invariantDerivation W) (pointEval W P) (k+1) hk).toLinearMap.comp (messageFunction W k)

theorem messageJet_injective {p k : ℕ} [CharP F p] (hk : k < p) (hk' : 0 < k)
    (P : {xy : F × F // W.Equation xy.1 xy.2}) (smooth : W.Nonsingular P.val.1 P.val.2) :
    Function.Injective (messageJet W k hk P) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  apply messageFunction_injective W k
  rw [map_zero]
  by_contra hf
  let f := messageFunction W k a
  have van : ∀ j < k+1, pointEval W P ((invariantDerivation W)^[j] f) = 0 := by
    have div := X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_zero.mp h)
    intro j hj
    have eq := div j hj
    rw [coeff_jetPolynomial _ _ hj] at eq
    exact (div_eq_zero_iff.mp eq).resolve_right (factorial_cast_nonzero (K := F) (hj.trans_le hk))
  have lim := smooth_jet_bound (ι := Unit) W (fun _ => P) (fun _ _ _ => Subsingleton.elim ..)
    (fun _ => smooth) hk (by omega) hf (fun _ => van)
  have budget := (messageFunction_range W k f).mp ⟨a, rfl⟩
  have upper := Polynomial.natDegree_le_iff_degree_le.mpr budget
  simp only [Fintype.card_unit, one_mul] at lim
  exact (Nat.not_succ_le_self k) (lim.trans upper)

/-- Linear recovery of every message from its jet at one smooth point. -/
theorem messageJet_leftInverse {p k : ℕ} [CharP F p] (hk : k < p) (hk' : 0 < k)
    (P : {xy : F × F // W.Equation xy.1 xy.2}) (smooth : W.Nonsingular P.val.1 P.val.2) :
    ∃ L : JetRing F (k+1) →ₗ[F] Message F k, L.comp (messageJet W k hk P) = LinearMap.id :=
  (messageJet W k hk P).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (messageJet_injective W hk hk' P smooth))

end EllipticCodes
