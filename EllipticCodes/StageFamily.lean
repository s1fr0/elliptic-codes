module

public import EllipticCodes.ScalarChart

/-! A finite family of regular charts for every solution of a scalar
differential equation, with uniform order and degree bounds. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial Finset

variable {R F α : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra F R] [Fintype α]

noncomputable def stageFamily (Q : MvPolynomial α R) :
    ℕ → Finset (MvPolynomial α R)
  | 0 => {Q}
  | b+1 => by
    classical
    exact (stageFamily Q b).biUnion (fun T => univ.image
      (fun i : Option α => i.elim T fun j => pderiv j T))

omit [IsDomain R] in
theorem family_step (Q : MvPolynomial α R) {T} {b : ℕ}
    (mem : T ∈ stageFamily Q b) (i : Option α) :
    (i.elim T (fun j => pderiv j T)) ∈ stageFamily Q (b+1) := by
  classical
  exact mem_biUnion.mpr ⟨T, mem, mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

omit [IsDomain R] in
theorem stageFamily_card (Q : MvPolynomial α R) (b : ℕ) :
    (stageFamily Q b).card ≤ (Fintype.card α+1)^b := by
  classical
  induction b with
  | zero => simp [stageFamily]
  | succ b ih =>
    calc
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ stageFamily Q b, (Fintype.card α+1) := sum_le_sum fun t _ =>
        (card_image_le (f := fun i : Option α => i.elim t (fun j => pderiv j t))).trans (by simp)
      _ ≤ _ := by simpa [pow_succ] using Nat.mul_le_mul_right (Fintype.card α+1) ih

omit [IsDomain R] in
theorem stageFamily_degree (Q : MvPolynomial α R) (b : ℕ)
    {T} (mem : T ∈ stageFamily Q b) : T.totalDegree ≤ Q.totalDegree := by
  classical
  induction b generalizing T with
  | zero => simp [show T = Q by simpa [stageFamily] using mem]
  | succ b ih =>
    obtain ⟨U,hU,elem⟩ := mem_biUnion.mp mem
    obtain ⟨i,_,rfl⟩ := mem_image.mp elem
    cases i with
    | none => exact ih hU
    | some j =>
      by_cases z : pderiv j U = 0
      · simp [z]
      exact (partial_degree_drop U j z).le.trans (ih hU)

omit [IsDomain R] in
private theorem stage_level {n : ℕ} {Q T : MvPolynomial (Fin n) R} (stage : Stage Q T)
    (nz : T ≠ 0) : ∃ l, T ∈ stageFamily Q l ∧ l+T.totalDegree ≤ Q.totalDegree := by
  induction stage with
  | start => exact ⟨0, by simp [stageFamily], by omega⟩
  | @next T st i occurs highest ih =>
    obtain ⟨l, mem, deg⟩ := ih (fun z => nz (by rw [z, map_zero]))
    have hd := partial_degree_drop T i nz
    exact ⟨l+1,family_step Q mem (some i),by omega⟩

theorem regular_family {n p B : ℕ} [CharP R p] (Q : MvPolynomial (Fin n) R)
    (x : Fin n → R) (nonzero : Q ≠ 0) (root : aeval x Q = 0)
    (degree : Q.totalDegree ≤ B) (small : B < p) :
    ∃ T ∈ stageFamily Q B, ∃ i : Fin n, T.totalDegree ≤ B ∧ aeval x T = 0 ∧
      (∀ j ∈ T.vars, j ≤ i) ∧ aeval x (pderiv i T) ≠ 0 := by
  obtain ⟨T,i,st,zero,_,highest,sep⟩ := regular_stage Q x nonzero root (degree.trans_lt small)
  obtain ⟨l,mem,level⟩ := stage_level st (fun hz => sep (by simp [hz]))
  have extend : ∀ t, T ∈ stageFamily Q (l+t) := by
    intro t
    induction t with
    | zero => simpa using mem
    | succ t ih => exact family_step Q ih none
  exact ⟨T,by simpa [Nat.add_sub_of_le (by omega : l ≤ B)] using extend (B-l),
    i,by omega,zero,highest,sep⟩

def jetInclude {d : ℕ} (r : Fin (d+1)) (i : Fin (r.val+1)) : Fin (d+1) := ⟨i.val, by omega⟩

def jetClamp {d : ℕ} (r : Fin (d+1)) (i : Fin (d+1)) : Fin (r.val+1) :=
  ⟨min i.val r.val, by omega⟩

noncomputable def shortStage {d : ℕ} (r : Fin (d+1)) (T : MvPolynomial (Fin (d+1)) R) :=
  rename (jetClamp r) T

omit [IsDomain R] in
theorem include_shortStage {d : ℕ} (r : Fin (d+1)) (T : MvPolynomial (Fin (d+1)) R)
    (highest : ∀ j ∈ T.vars, j ≤ r) : rename (jetInclude r) (shortStage r T) = T := by
  rw [shortStage, rename_rename]
  apply hom_congr_vars (f₁ := (rename (jetInclude r ∘ jetClamp r)).toRingHom)
    (f₂ := RingHom.id _) _ _ rfl
  · ext; simp
  · intro i hi _
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, RingHom.id_apply]
    congr 1
    exact Fin.ext (min_eq_left (highest i hi))

omit [IsDomain R] in
theorem shortStage_regular (D : Derivation F R R) {d : ℕ} (f : R) (r : Fin (d+1))
    (T : MvPolynomial (Fin (d+1)) R) (highest : ∀ j ∈ T.vars, j ≤ r)
    (root : eval (derivativeWord D f d) T = 0)
    (reg : eval (derivativeWord D f d) (pderiv r T) ≠ 0) :
    eval (derivativeWord D f r.val) (shortStage r T) = 0 ∧
    eval (derivativeWord D f r.val) (pderiv (Fin.last r.val) (shortStage r T)) ≠ 0 := by
  have eq := include_shortStage r T highest
  have inj : Function.Injective (jetInclude r) := fun _ _ h => Fin.ext (congrArg (Fin.val (n := d+1)) h)
  have sep := pderiv_rename inj (Fin.last r.val) (shortStage r T)
  have last : jetInclude r (Fin.last r.val) = r := Fin.ext rfl
  rw [eq,last] at sep
  have ev (P : MvPolynomial (Fin (r.val+1)) R) :
      eval (derivativeWord D f d) (rename (jetInclude r) P) = eval (derivativeWord D f r.val) P :=
    eval_rename _ _ _
  exact ⟨(ev _).symm.trans ((congrArg (eval (derivativeWord D f d)) eq).trans root),
    fun hz => reg ((congrArg (eval (derivativeWord D f d)) sep).trans ((ev _).trans hz))⟩

end EllipticCodes
