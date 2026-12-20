/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PriceReconstruction
import LocaleLean.Integration.ObservableClassification

/-! # One price function cannot specify the random observables

Even an infinite or nonfaithful valuation, supplemented by any finite
number of marked regions, admits continuum many different observable
families with exactly those prices and marks. Only a single finite
clopen patch is needed for the general reduction.
-/

namespace SigmaValuation
open SigmaSublocale
open scoped ENNReal
variable {Y : Type*} [SigmaFrame Y] (ν η : SigmaValuation Y)

/-- Agreement on the opens of an open part gives agreement throughout
its sublocale interval, including when the valuations are infinite. -/
theorem outerSub_agree_below {u : Y} (h : ∀ v ≤ u, ν v = η v)
    {Z : SigmaSublocale Y} (sub : Z ≤ openSub u) : ν.outerSub Z = η.outerSub Z := by
  have le (ν η : SigmaValuation Y) (eq : ∀ v ≤ u, ν v = η v) : ν.outerSub Z ≤ η.outerSub Z := by
    apply _root_.le_iInf₂
    intro v hv
    have bound : Z ≤ openSub (u ⊓ v) := by rw [openSub_inf]; exact le_inf sub hv
    exact (ν.outerSub_le_of_le bound).trans ((eq _ inf_le_left).le.trans (η.mono inf_le_right))
  exact le_antisymm (le ν η h) (le η ν fun v hv => (h v hv).symm)

theorem outerSub_split (fit : IsFitted Y) {A B : SigmaSublocale Y} (c : IsCompl A B)
    (Z : SigmaSublocale Y) :
    ν.outerSub (A ⊓ Z) + ν.outerSub (B ⊓ Z) = ν.outerSub Z := by
  have d : Disjoint (A ⊓ Z) (B ⊓ Z) := c.disjoint.mono inf_le_left inf_le_left
  rw [ν.outerSub_modular fit,d.eq_bot,ν.outerSub_bot,add_zero,← inf_sup_right,
    c.sup_eq_top,top_inf_eq]

end SigmaValuation

namespace CantorSpace.ClosedNull
open TopologicalSpace MeasureTheory Filter NoAlarm NullPieces SigmaSublocale
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "m" => cantorMeasure
local notation "μ" => randomValuation

open LocaleLean.Integration SigmaValuation
open scoped ENNReal
open SigmaCompleteLattice Random

/-- Normalize a faithful finite law, allowing its own units of price. -/
theorem faithful_coordinates (ν : SigmaValuation X) [IsFiniteValuation ν]
    (faith : IsFaithful ν) :
    ∃ f : X ≃o X, ∀ Z, (ν ⊤)⁻¹ * ν.outerSub (f.sublocales Z) = (μ).outerSub Z := by
  have nz : ν ⊤ ≠ 0 := fun h => bot_ne_top (faith _ _ bot_le (ν.map_bot.trans h.symm))
  have fin := ν.measure_ne_top ⊤
  let c := (ν ⊤)⁻¹
  have cn : c ≠ 0 := ENNReal.inv_ne_zero.mpr fin
  have cf : c ≠ ⊤ := ENNReal.inv_ne_top.mpr nz
  let η : SigmaValuation X := {
    toFun := fun u => c * ν u
    map_bot' := by rw [ν.map_bot,mul_zero]
    monotone' := fun _ _ h => mul_le_mul_right (ν.mono h) c
    modular' := fun u v => by rw [← mul_add,ν.modular,mul_add]
    σcontinuous' := fun f h => by rw [ν.σcontinuous h,ENNReal.mul_iSup] }
  have : IsProbabilityValuation η := ⟨ENNReal.inv_mul_cancel nz fin⟩
  have strict : IsFaithful η := fun u v le eq => faith u v le ((ENNReal.mul_right_inj cn cf).mp eq)
  obtain ⟨f,eq⟩ := faithful_law_orbit η strict
  have mass := (η.outer_agree_iff random_fitted f.sublocales random_fitted μ).mpr
    (fun u => by rw [f.sublocales_open,η.outerSub_openSub,eq])
  refine ⟨f,fun Z => Eq.trans ?_ (mass Z)⟩
  change c * (⨅ u : X, ⨅ _ : f.sublocales Z ≤ openSub u, ν u) = _
  simp_rw [ENNReal.mul_iInf_of_ne cn cf]
  rfl

/-- A continuum of families fixing local data and a faithful law. -/
theorem faithful_many (ν : SigmaValuation X) [IsFiniteValuation ν]
    (faith : IsFaithful ν) {A : L} (proper : A ≠ ⊤) {S : Set L} (fin : S.Finite) :
    ∃ e : Set ℕ → (Piece ≃o Piece), Function.Injective (family ∘ e) ∧
      ∀ t, Keeps ν (extend (e t)) ∧ ∀ Z ∈ Set.Iic A ∪ S, extend (e t) Z = Z := by
  obtain ⟨f,price⟩ := faithful_coordinates ν faith
  let d := f.sublocales
  have n : d.symm A ≠ ⊤ := fun eq => proper ((d.apply_symm_apply A).symm.trans
    ((congrArg d eq).trans d.map_top))
  obtain ⟨e,inj,fix⟩ := continuum_families (hasPatch_below n (fin.image d.symm))
  let g (t) := restrict ((d.symm.trans (extend (e t))).trans d)
  have image (t) : family (g t) = d '' family (e t) := by
    have eq (u) : d.symm (openSub (f u)) = openSub u :=
      (congrArg d.symm (f.sublocales_open u).symm).trans (d.symm_apply_apply _)
    unfold family g
    rw [extend_restrict,← f.surjective.range_comp,← Set.range_comp]
    congr 1
    funext u
    simp only [Function.comp_apply,OrderIso.trans_apply,eq]
  refine ⟨g,fun t s h => inj ((Set.image_injective.mpr d.injective)
    ((image t).symm.trans (h.trans (image s)))),fun t => ?_⟩
  unfold g
  rw [extend_restrict]
  constructor
  · intro Z
    obtain ⟨Y,rfl⟩ := d.surjective Z
    rw [OrderIso.trans_apply,OrderIso.trans_apply,d.symm_apply_apply]
    have nz : ν ⊤ ≠ 0 := fun h => bot_ne_top (faith _ _ bot_le (ν.map_bot.trans h.symm))
    apply (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr (ν.measure_ne_top ⊤))
      (ENNReal.inv_ne_top.mpr nz)).mp
    exact (price _).trans (((fix t).1 _).trans (price _).symm)
  intro Z mem
  have sub : d.symm Z ∈ Set.Iic (d.symm A) ∪ d.symm '' S :=
    mem.imp (fun h => d.symm.monotone h) (Set.mem_image_of_mem _)
  rw [OrderIso.trans_apply,OrderIso.trans_apply,(fix t).2 _ sub,d.apply_symm_apply]

/-- The preservers of a finite patch, fixing its complement pointwise,
preserve every price of the original (possibly infinite) law. -/
private theorem patch (ν η : SigmaValuation X) {u : X} {A : L} (c : IsCompl (openSub u) A)
    (eq : ∀ v ≤ u, ν v = η v) {e : L ≃o L} (keep : Keeps η e) (fix : ∀ Z ≤ A, e Z = Z) :
    Keeps ν e := by
  intro Z
  have a := fix A le_rfl
  have t := e.isCompl_iff.mp c
  rw [a] at t
  have o := t.left_unique c
  rw [← ν.outerSub_split random_fitted c (e Z),← ν.outerSub_split random_fitted c Z,
    ν.outerSub_agree_below η eq (inf_le_left (b := e Z)),
    ν.outerSub_agree_below η eq (inf_le_left (b := Z))]
  have l : e (openSub u ⊓ Z) = openSub u ⊓ e Z := by rw [e.map_inf,o]
  have r : A ⊓ e Z = A ⊓ Z := by
    have s := fix (A ⊓ Z) inf_le_left
    rwa [e.map_inf,a] at s
  rw [← l,keep _,r]

private theorem finite_patch (ν : SigmaValuation X) (c : Clopen X) (nz : c.elt ≠ ⊥)
    (cost : ν c.elt ≠ ⊤) {S : Set L} (fin : S.Finite) :
    ∃ e : Set ℕ → (Piece ≃o Piece), Function.Injective (family ∘ e) ∧
      ∀ t, Keeps ν (extend (e t)) ∧ ∀ Z ∈ S, extend (e t) Z = Z := by
  let A := openSub c.compl
  have pair : IsCompl (openSub c.elt) A := IsCompl.of_eq
    (by unfold A; rw [← openSub_inf,c.isCompl'.inf_eq_bot,openSub_bot])
    (by unfold A; rw [← openSub_sup,c.isCompl'.sup_eq_top,openSub_top])
  have proper : A ≠ ⊤ := by
    intro top
    have eq := pair.inf_eq_bot
    rw [top,inf_top_eq,← openSub_bot (α := X)] at eq
    exact nz (bot_unique (openSub_le_openSub_iff.mp eq.le))
  let η := ν.restrict c.elt
  have : IsFiniteValuation η := ν.restrict_isFiniteValuation _ cost
  by_cases full : ran η ⊔ A = ⊤
  · let τ := (μ).restrict c.compl
    have : IsFiniteValuation τ := (μ).restrict_isFiniteValuation _ ((μ).measure_ne_top _)
    have le : A ≤ ran τ := by
      apply random_fitted
      intro u sub
      have eq := (ran_le_openSub_iff τ random_fitted u).mp sub
      change μ (c.compl ⊓ u) = μ (c.compl ⊓ ⊤) at eq
      rw [inf_top_eq] at eq
      exact openSub_mono (inf_eq_left.mp (randomValuation_faithful _ _ inf_le_left eq))
    have strict : IsFaithful (sumLaw η τ) := by
      rw [← ran_eq_top_iff _ random_fitted,ran_sum η random_fitted]
      exact top_unique (full.ge.trans (sup_le_sup_left le _))
    obtain ⟨e,inj,h⟩ := faithful_many _ strict proper fin
    refine ⟨e,inj,fun t => ⟨patch ν (sumLaw η τ) pair ?_ (h t).1
      (fun Z le => (h t).2 Z (.inl le)),fun Z mem => (h t).2 Z (.inr mem)⟩⟩
    intro v sub
    change ν v = ν (c.elt ⊓ v) + μ (c.compl ⊓ v)
    rw [inf_eq_right.mpr sub,(c.isCompl'.symm.disjoint.mono_right sub).eq_bot,
      (μ).map_bot,add_zero]
  obtain ⟨e,inj,h⟩ := continuum_families (hasPatch_below full fin)
  refine ⟨e,inj,fun t => ⟨patch ν η pair (fun v sub => by
    unfold η; rw [restrict_apply,inf_eq_right.mpr sub]) ?_
    (fun Z le => (h t).2 Z (.inl (le.trans le_sup_right))),fun Z mem => (h t).2 Z (.inr mem)⟩⟩
  intro Z
  have fix (Y : L) (le : Y ≤ ran η) := (h t).2 Y (.inl (le.trans le_sup_left))
  have agree := fix (ran η ⊓ Z) inf_le_left
  rw [OrderIso.map_inf,fix _ le_rfl] at agree
  rw [← outerSub_ran_inf η random_fitted (extend (e t) Z),agree,outerSub_ran_inf η random_fitted]

/-- No finiteness, normalization or faithfulness hypothesis on the law. -/
theorem one_price (ν : SigmaValuation X) {S : Set L} (fin : S.Finite) :
    ∃ e : Set ℕ → (Piece ≃o Piece), Function.Injective (family ∘ e) ∧
      ∀ t, Keeps ν (extend (e t)) ∧ ∀ Z ∈ S, extend (e t) Z = Z := by
  by_cases finite : ∃ u, u ≠ ⊥ ∧ ν u ≠ ⊤
  · obtain ⟨u,nz,cost⟩ := finite
    obtain ⟨C,rfl⟩ := random_clopen_cover u
    obtain ⟨i,ne⟩ : ∃ i, (C i).elt ≠ ⊥ := by
      by_contra! bad
      exact nz (bot_unique (σSup_le _ _ (fun i => (bad i).le)))
    exact finite_patch ν (C i) ne
      (ne_top_of_le_ne_top cost (ν.mono (le_σSup (fun i => (C i).elt) i))) fin
  have all (Z : L) (ne : Z ≠ ⊥) : ν.outerSub Z = ⊤ := by
    apply top_unique
    apply _root_.le_iInf₂
    intro u sub
    have nz : u ≠ ⊥ := fun eq => ne (bot_unique
      ((show Z ≤ openSub u from sub).trans (by rw [eq,openSub_bot])))
    exact (show ν u = ⊤ from not_not.mp (fun bad => finite ⟨u,nz,bad⟩)).ge
  obtain ⟨e,inj,h⟩ := continuum_families (hasPatch_finite fin)
  refine ⟨e,inj,fun t => ⟨fun Z => ?_,(h t).2⟩⟩
  by_cases ne : Z = ⊥
  · rw [ne,OrderIso.map_bot]
  rw [all Z ne,all _ (fun eq => ne ((extend (e t)).injective
    (eq.trans (extend (e t)).map_bot.symm)))]

end
end CantorSpace.ClosedNull
