/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StreamPresentation

/-! # Calculus of ordinary representatives for Gδ regions

Equality off a countable union of closed null sets suffices. A single
countably complete filter lets us perform all countable intersections
and pass simultaneously to ordinary representatives for a sequence.
-/

namespace SigmaSublocale
open Order
variable {Y : Type*} [SigmaFrame Y]

theorem IsGDelta.countable_inf {Z : ℕ → SigmaSublocale Y} (fit : IsFitted Y)
    (h : ∀ i, IsGDelta (Z i)) : IsGDelta (⨅ i, Z i) :=
  (gdelta_iff_dual_lindelof fit _).mpr
    (Frame.IsLindelofElem.σSup (fun i => OrderDual.toDual (Z i))
      (fun i => (h i).dual_lindelof))

theorem IsGDelta.binary_inf {A B : SigmaSublocale Y} (fit : IsFitted Y)
    (a : IsGDelta A) (b : IsGDelta B) : IsGDelta (A ⊓ B) :=
  (gdelta_iff_dual_lindelof fit _).mpr (a.dual_lindelof.sup b.dual_lindelof)

/-- The Gδ order of any fitted σ-frame recovers the complete lattice. -/
theorem gdeltaBasis (fit : IsFitted Y) :
    MeetBasis {z : SigmaSublocale Y | IsGDelta z} where
  complete T _ := ⟨_,isGLB_sInf T⟩
  above p := ⟨⊤,gdelta_of_complemented fit ⟨_,isCompl_top_bot⟩,le_top⟩
  determine p r h := fit p r fun u le =>
    h _ (gdelta_of_complemented fit ⟨_,openSub_isCompl_closedSub u⟩) le
  witness := by
    rintro q (g : q.IsGDelta) S ⟨x,hx⟩ h
    have le : InfSet.sInf S ≤ q := h _ (isGLB_sInf S).1
    obtain ⟨T,sub,ct,cov⟩ := g.dual_lindelof (show Set (SigmaSublocale Y)ᵒᵈ from S) le
    let U : Set (SigmaSublocale Y) := T
    refine ⟨insert x U, Set.insert_subset hx sub, Set.insert_nonempty _ _,
      (show U.Countable from ct).insert x, fun y hy => ?_⟩
    exact (_root_.le_sInf fun _ h => hy (Set.mem_insert_of_mem x h)).trans
      (show InfSet.sInf U ≤ q from cov)
  closed T incl ne ct p glb := by
    obtain ⟨f,rfl⟩ := ct.exists_eq_range ne
    rw [glb.unique (isGLB_sInf _)]
    exact IsGDelta.countable_inf fit (Z := f) (fun n => incl (Set.mem_range_self n))

end SigmaSublocale

namespace CantorSpace.ClosedNull
open TopologicalSpace MeasureTheory Filter NoAlarm NullPieces SigmaSublocale
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "m" => cantorMeasure
local notation "μ" => randomValuation

/-- Large sets are those with complement in the closed-null ideal. -/
def large : Filter Ω where
  sets := {A | Small Aᶜ}
  univ_sets := by simpa using Small.empty
  sets_of_superset h s := Small.mono h (Set.compl_subset_compl.mpr s)
  inter_sets {a b} h k := by
    change Small (a ∩ b)ᶜ
    rw [Set.compl_inter]
    exact Small.union h k

instance : CountableInterFilter large where
  countable_sInter_mem S ct h := by
    rcases S.eq_empty_or_nonempty with rfl | ne
    · rw [Set.sInter_empty]; exact Filter.univ_mem
    obtain ⟨f,rfl⟩ := ct.exists_eq_range ne
    rw [Set.sInter_range]
    change Small (⋂ i, f i)ᶜ
    rw [Set.compl_iInter]
    exact Small.iUnion fun i => h _ (Set.mem_range_self i)

theorem subset_iff_small (A B : Set Ω) : A ≤ᶠ[large] B ↔ Small (A \ B) := by
  change Small {x | x ∈ A → x ∈ B}ᶜ ↔ _
  rw [show {x | x ∈ A → x ∈ B}ᶜ = A \ B by ext; simp]

theorem ae_le_large : ae m ≤ large := fun _ h => mem_ae_iff.mpr (Small.null h)

/-- The ordinary set A has Gδ representative Z modulo the closed-null ideal. -/
def Rep (A : Set Ω) (Z : L) : Prop :=
  ∃ g : Test, A =ᶠ[large] g.carrier ∧ g.realize.val = Z

theorem Test.rep (g : Test) : Rep g.carrier g.realize.val := ⟨g,.rfl,rfl⟩

namespace Rep
variable {A B : Set Ω} {Z W : L}

theorem exists_set (h : IsGDelta Z) : ∃ A, Rep A Z := by
  obtain ⟨g,eq⟩ := Test.onto ⟨Z,h⟩
  exact ⟨_,g,.rfl,congrArg Subtype.val eq⟩

theorem gdelta (h : Rep A Z) : IsGDelta Z :=
  let ⟨g,_,eq⟩ := h
  eq ▸ g.realize.property

theorem congr (h : Rep A Z) (eq : B =ᶠ[large] A) : Rep B Z :=
  let ⟨g,k,e⟩ := h
  ⟨g,eq.trans k,e⟩

theorem le_iff (a : Rep A Z) (b : Rep B W) : Z ≤ W ↔ A ≤ᶠ[large] B := by
  obtain ⟨g,hg,rfl⟩ := a
  obtain ⟨k,hk,rfl⟩ := b
  have test : g.realize.val ≤ k.realize.val ↔ g.carrier ≤ᶠ[large] k.carrier :=
    (Test.realize_le_iff g k).trans (subset_iff_small _ _).symm
  rw [test]
  exact ⟨fun h => hg.subset.trans (h.trans hk.symm.subset),
    fun h => hg.symm.subset.trans (h.trans hk.subset)⟩

theorem eq_iff (a : Rep A Z) (b : Rep B W) : Z = W ↔ A =ᶠ[large] B :=
  ⟨fun h => ((a.le_iff b).mp h.le).antisymm ((b.le_iff a).mp h.ge),
    fun h => le_antisymm ((a.le_iff b).mpr h.subset) ((b.le_iff a).mpr h.symm.subset)⟩

theorem mass (h : Rep A Z) : (μ).outerSub Z = m A := by
  obtain ⟨g,eq,rfl⟩ := h
  exact g.mass.trans (measure_congr (eq.symm.filter_mono ae_le_large))

theorem basic (u : V) : Rep (u : Set Ω) (openSub (randomMap u)) := by
  let g : Test := ⟨u,u.isOpen.isGδ⟩
  refine ⟨g,.rfl,?_⟩
  rw [g.of_presentation (U := fun _ => u) (by ext; simp [streams,g]), region,
    SigmaSublocale.iInf_eq_sInf]
  change (⨅ _ : ℕ, openSub (randomMap u)) = _
  simp

theorem univ : Rep Set.univ ⊤ := by
  change Rep ((⊤ : V) : Set Ω) _
  simpa only [randomMap.map_top,openSub_top] using basic ⊤

theorem empty : Rep ∅ ⊥ := by
  change Rep ((⊥ : V) : Set Ω) _
  simpa only [randomMap.map_bot,openSub_bot] using basic ⊥

theorem iInter {a : ℕ → Set Ω} {z : ℕ → L} (h : ∀ i, Rep (a i) (z i)) :
    Rep (⋂ i, a i) (⨅ i, z i) := by
  choose g eq val using h
  let t : Test := ⟨⋂ i, (g i).carrier, IsGδ.iInter fun i => (g i).gdelta⟩
  refine ⟨t, EventuallyEqSet.countable_iInter eq, le_antisymm (_root_.le_iInf fun i => ?_) ?_⟩
  · rw [← val i,t.rep.le_iff (g i).rep]
    exact Eventually.of_forall fun _ hx => Set.mem_iInter.mp hx i
  obtain ⟨s,r⟩ := exists_set
    (IsGDelta.countable_inf random_fitted (Z := z) (fun i => val i ▸ (g i).realize.property))
  rw [r.le_iff t.rep]
  have le (i : ℕ) : s ≤ᶠ[large] (g i).carrier :=
    (r.le_iff (g i).rep).mp ((val i).symm ▸ _root_.iInf_le z i)
  have all : ∀ᶠ x in large, ∀ i, x ∈ s → x ∈ (g i).carrier :=
    eventually_countable_forall.mpr le
  exact all.mono fun _ h hx => Set.mem_iInter.mpr (fun i => h i hx)

theorem inter (a : Rep A Z) (b : Rep B W) : Rep (A ∩ B) (Z ⊓ W) := by
  obtain ⟨g,hg,rfl⟩ := a
  obtain ⟨k,hk,rfl⟩ := b
  let t : Test := ⟨_,g.gdelta.inter k.gdelta⟩
  refine ⟨t,hg.inter hk,le_antisymm (le_inf ?_ ?_) ?_⟩
  · exact (t.rep.le_iff g.rep).mpr (Eventually.of_forall fun _ hx => hx.1)
  · exact (t.rep.le_iff k.rep).mpr (Eventually.of_forall fun _ hx => hx.2)
  obtain ⟨s,r⟩ := exists_set
    (IsGDelta.binary_inf random_fitted g.realize.property k.realize.property)
  apply (r.le_iff t.rep).mpr
  filter_upwards [(r.le_iff g.rep).mp inf_le_left,(r.le_iff k.rep).mp inf_le_right] with x h l
  exact fun hx => ⟨h hx,l hx⟩

theorem union (a : Rep A Z) (b : Rep B W) : Rep (A ∪ B) (Z ⊔ W) := by
  obtain ⟨g,hg,rfl⟩ := a
  obtain ⟨k,hk,rfl⟩ := b
  let t : Test := ⟨_,g.gdelta.union k.gdelta⟩
  refine ⟨t,hg.union hk,le_antisymm ?_ (sup_le ?_ ?_)⟩
  · apply random_fitted
    intro v le
    obtain ⟨u,rfl⟩ := randomMap_surjective v
    apply (t.rep.le_iff (basic u)).mpr
    filter_upwards [(g.rep.le_iff (basic u)).mp (le_sup_left.trans le),
      (k.rep.le_iff (basic u)).mp (le_sup_right.trans le)] with x h l
    exact fun hx => Or.elim hx h l
  · exact (g.rep.le_iff t.rep).mpr (Eventually.of_forall fun _ hx => Or.inl hx)
  exact (k.rep.le_iff t.rep).mpr (Eventually.of_forall fun _ hx => Or.inr hx)

theorem compl (a : Rep A Z) (c : IsCompl Z W) : Rep Aᶜ W := by
  obtain ⟨s,h⟩ := exists_set (gdelta_of_complemented random_fitted ⟨_,c.symm⟩)
  refine h.congr (eventuallyEqSet_iff.mpr ?_)
  have dis := ((a.inter h).eq_iff empty).mp c.inf_eq_bot
  have cov := ((a.union h).eq_iff univ).mp c.sup_eq_top
  filter_upwards [dis.mem_iff,cov.mem_iff] with x d v
  simp only [Set.mem_inter_iff,Set.mem_empty_iff_false,iff_false,
    Set.mem_union,Set.mem_univ,iff_true,Set.mem_compl_iff] at *
  tauto

theorem bot_iff (a : Rep A Z) : Z = ⊥ ↔ Small A := by
  rw [← le_bot_iff,a.le_iff empty,subset_iff_small,Set.sdiff_empty]

end Rep
end
end CantorSpace.ClosedNull
