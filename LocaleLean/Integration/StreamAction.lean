/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StreamRegions
import LocaleLean.Integration.ObservableMarks
import LocaleLean.SigmaSublocale.CoframeMaps

/-! # Realizing every coframe map by an ordinary stream map

Choose a Gδ representative of each image of a bit. Their membership
indicators specify a Borel function on ordinary streams. The local
open join law promotes this coordinate description to every Gδ region.
-/

namespace CantorSpace.ClosedNull
open TopologicalSpace MeasureTheory Filter NoAlarm NullPieces SigmaSublocale
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "m" => cantorMeasure
local notation "μ" => randomValuation

open SigmaCompleteLattice LocaleLean.Integration

/-- The ordinary stream function f implements the coframe map e by inverse image.
Only the countably many positive bit tests appear in the definition. -/
structure Pulls (f : Ω → Ω) (e : L → L) : Prop where
  coframe : Order.IsCoframeMap e
  coord : ∀ i, Rep {x | f x i = true} (e (openSub (bit i)))

theorem coframe_borel {e : L → L} (h : Order.IsCoframeMap e) :
    ∃ f : Ω → Ω, Measurable f ∧ Pulls f e := by
  classical
  have select (i : ℕ) : ∃ A : Test, A.realize.val = e (openSub (bit i)) := by
    have gd := gdelta_of_complemented random_fitted
      ⟨_,h.isCompl (openSub_isCompl_closedSub (bit i))⟩
    obtain ⟨g,eq⟩ := Test.onto ⟨_,gd⟩
    exact ⟨g,congrArg Subtype.val eq⟩
  choose A hv using select
  let f (x : Ω) (i : ℕ) := decide (x ∈ (A i).carrier)
  have set (i) : {x | f x i = true} = (A i).carrier := by ext; simp [f]
  refine ⟨f,Measurable.of_eval fun i => measurable_to_bool ?_,h,fun i => ?_⟩
  · change MeasurableSet {x | f x i = true}
    rw [set]
    exact (A i).gdelta.measurableSet
  rw [set]
  exact ⟨_,.rfl,hv i⟩

namespace Pulls
variable {f g : Ω → Ω} {e d : L → L} (h : Pulls f e)
include h

theorem unique (r : Pulls g e) : f =ᶠ[large] g := by
  have all : ∀ᶠ x in large, ∀ i, f x i = g x i :=
    eventually_countable_forall.mpr fun i =>
      (((h.coord i).eq_iff (r.coord i)).mp rfl).mem_iff.mono fun _ hi => Bool.eq_iff_iff.mpr hi
  exact all.mono fun _ a => funext a

theorem single (i : ℕ) (w : Ω) :
    Rep (f ⁻¹' ((cylinder {i} w).elt : Set Ω))
      (e (openSub (randomMap (cylinder {i} w).elt))) := by
  cases hw : w i with
  | true =>
    have eq : (cylinder {i} w).elt = (cylinder {i} (fun _ => true)).elt := by ext; simp [hw]
    rw [eq]
    apply (h.coord i).congr
    apply EventuallyEqSet.of_eq
    ext x
    simp
  | false =>
    have c : IsCompl (openSub (bit i)) (openSub (randomMap (cylinder {i} w).elt)) := by
      unfold bit
      apply IsCompl.of_eq
      · rw [← openSub_inf,← randomMap.map_inf,← openSub_bot (α := X),← randomMap.map_bot]
        congr 2
        ext x
        simp [hw]
      rw [← openSub_sup,← randomMap.map_sup,← openSub_top (α := X),← randomMap.map_top]
      congr 2
      ext x
      cases hx : x i <;> simp [hw,hx]
    apply ((h.coord i).compl (h.coframe.isCompl c)).congr
    apply EventuallyEqSet.of_eq
    ext x
    simp [hw]

theorem cylinder_preimage (s : Finset ℕ) (w : Ω) :
    Rep (f ⁻¹' ((cylinder s w).elt : Set Ω)) (e (openSub (randomMap (cylinder s w).elt))) := by
  induction s using Finset.induction_on with
  | empty =>
    have eq : (cylinder ∅ w).elt = ⊤ := by ext; simp
    rw [eq,randomMap.map_top,openSub_top,h.coframe.map_top]
    exact Rep.univ
  | @insert i s _ ih =>
    have eq : (cylinder (insert i s) w).elt = (cylinder {i} w).elt ⊓ (cylinder s w).elt := by
      ext x
      simp
    rw [eq,randomMap.map_inf,openSub_inf,h.coframe.map_inf]
    exact (h.single i w).inter ih

/-- Passing from cylinders to opens uses the closed complements,
which turn countable unions of opens into true meets of regions. -/
theorem opens (u : V) : Rep (f ⁻¹' (u : Set Ω)) (e (openSub (randomMap u))) := by
  obtain ⟨C,cov,each⟩ := prefix_cover u
  let a (i) := randomMap (C i).elt
  have complement (i) : Rep (f ⁻¹' ((C i).elt : Set Ω))ᶜ (e (closedSub (a i))) := by
    apply Rep.compl _ (h.coframe.isCompl (openSub_isCompl_closedSub _))
    unfold a
    rcases each i with hi | ⟨n,w,hi⟩
    · rw [hi,show (⊥ : Clopen V).elt = ⊥ from rfl,randomMap.map_bot,openSub_bot,h.coframe.map_bot]
      exact Rep.empty
    rw [hi]
    exact h.cylinder_preimage _ _
  have cu : (u : Set Ω) = ⋃ i, ((C i).elt : Set Ω) := by
    rw [← cov]
    exact Opens.coe_iSup _
  have cv : (⨅ i, e (closedSub (a i))) = e (closedSub (randomMap u)) := by
    rw [← h.coframe.map_iInf,← cov,randomMap.map_σSup]
    apply congrArg e
    exact le_antisymm (le_closedSub_σSup _ _ fun i => _root_.iInf_le _ i)
      (_root_.le_iInf (closedSub_σSup_le _))
  have r := Rep.iInter complement
  rw [cv,← Set.compl_iUnion,← Set.preimage_iUnion,← cu] at r
  simpa only [compl_compl] using r.compl (h.coframe.isCompl (closedSub_isCompl_openSub _))

theorem test (A : Test) : Rep (f ⁻¹' A.carrier) (e A.realize.val) := by
  obtain ⟨u,eq⟩ := A.presentation
  rw [A.of_presentation eq,← eq,streams,Set.preimage_iInter,region,SigmaSublocale.iInf_eq_sInf]
  change Rep _ (e (⨅ i, openSub (randomMap (u i))))
  rw [h.coframe.map_iInf]
  exact Rep.iInter fun i => h.opens _

theorem preimage_small {A : Set Ω} (a : Small A) : Small (f ⁻¹' A) := by
  obtain ⟨F,good,sub⟩ := a
  apply Small.mono _ (Set.preimage_mono (f := f) sub)
  rw [Set.preimage_iUnion]
  apply Small.iUnion
  intro i
  let t : Test := ⟨F i,(good i).1.isGδ⟩
  have zero : t.realize.val = ⊥ := t.rep.bot_iff.mpr (Small.of_closed (good i).1 (good i).2)
  exact (h.test t).bot_iff.mp (by rw [zero,h.coframe.map_bot])

theorem tendsto : Tendsto f large large :=
  tendsto_def.mpr fun _ hA => h.preimage_small hA

theorem preimage {A : Set Ω} {Z : L} (r : Rep A Z) : Rep (f ⁻¹' A) (e Z) := by
  obtain ⟨t,eq,rfl⟩ := r
  exact (h.test t).congr (eventuallyEqSet_iff.mpr (h.tendsto.eventually eq.mem_iff))

theorem comp (k : Pulls g d) : Pulls (g ∘ f) (e ∘ d) :=
  ⟨k.coframe.comp h.coframe,fun i => h.preimage (k.coord i)⟩

theorem eq_iff (k : Pulls g d) : e = d ↔ f =ᶠ[large] g := by
  refine ⟨fun eq => h.unique (eq.symm ▸ k),fun eq => ?_⟩
  apply Observable.coframe_ext h.coframe k.coframe
  intro u
  obtain ⟨v,rfl⟩ := randomMap_surjective u
  exact ((h.opens v).eq_iff (k.opens v)).mpr (eq.preimage _)

end Pulls

/-- The inverse-image convention. Only the countably many positive bit
tests appear in the definition. -/
def Represents (f : Ω → Ω) (e : L ≃o L) : Prop :=
  ∀ i, Rep {x | f x i = true} (e (openSub (bit i)))

theorem exists_borel (e : L ≃o L) : ∃ f : Ω → Ω, Measurable f ∧ Represents f e := by
  obtain ⟨f,mf,r⟩ := coframe_borel (Order.IsCoframeMap.of_iso e)
  exact ⟨f,mf,r.coord⟩

namespace Represents
variable {f g : Ω → Ω} {e d : L ≃o L} (h : Represents f e)
include h

theorem pulls : Pulls f e := ⟨Order.IsCoframeMap.of_iso e,h⟩

theorem unique (r : Represents g e) : f =ᶠ[large] g := h.pulls.unique r.pulls

theorem opens (u : V) : Rep (f ⁻¹' (u : Set Ω)) (e (openSub (randomMap u))) :=
  h.pulls.opens u

theorem tendsto : Tendsto f large large := h.pulls.tendsto

theorem preimage {A : Set Ω} {Z : L} (r : Rep A Z) : Rep (f ⁻¹' A) (e Z) :=
  h.pulls.preimage r

theorem comp (k : Represents g d) : Represents (g ∘ f) (d.trans e) :=
  fun i => h.preimage (k i)

omit h in
theorem identity : Represents id (OrderIso.refl _) := by
  intro i
  have eq : {x : Ω | id x i = true} =
      ((cylinder {i} (fun _ => true)).elt : Set Ω) := by ext; simp
  rw [eq]
  exact Rep.basic _

theorem inverse (k : Represents g e.symm) : (g ∘ f) =ᶠ[large] id := by
  have r := h.comp k
  rw [OrderIso.symm_trans_self] at r
  exact r.unique identity

end Represents
end
end CantorSpace.ClosedNull
