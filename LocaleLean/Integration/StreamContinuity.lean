/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StreamFaithful

/-! # Recognizing observable maps on ordinary streams

An order symmetry sends opens to opens precisely when its representing
function is continuous on a conull Gδ domain. The same domain works
for every ordinary open. Partial continuity with this strong domain
condition and ordinary nonsingularity already imply admissibility.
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


variable {f g : Ω → Ω} {e : L ≃o L} {S T : Set Ω}

/-- Equivalently, S contains a conull Gδ. -/
theorem large_iff (S : Set Ω) :
    S ∈ large ↔ ∃ T ⊆ S, IsGδ T ∧ m Tᶜ = 0 := by
  constructor
  · rintro ⟨F,c,sub⟩
    let T := ⋂ i, (F i)ᶜ
    have eq : Tᶜ = ⋃ i, F i := by simp [T,Set.compl_iInter]
    refine ⟨T,Set.compl_subset_compl.mp ?_,IsGδ.iInter fun i =>
      (c i).1.isOpen_compl.isGδ,?_⟩
    · rwa [eq]
    rw [eq]
    exact (Small.iUnion fun i => Small.of_closed (c i).1 (c i).2).null
  rintro ⟨T,sub,gd,h⟩
  obtain ⟨u,o,rfl⟩ := gd.eq_iInter_nat
  apply Small.mono _ (Set.compl_subset_compl.mpr sub)
  rw [Set.compl_iInter] at h ⊢
  exact Small.iUnion fun i => Small.of_closed (o i).isClosed_compl
    (measure_mono_null (Set.subset_iUnion (fun n => (u n)ᶜ) i) h)

def ContinuousOffSmall (f : Ω → Ω) : Prop :=
  ∃ S ∈ large, ContinuousOn f S

theorem continuousOffSmall_iff (f : Ω → Ω) : ContinuousOffSmall f ↔
    ∀ u : V, ∃ v : V, f ⁻¹' (u : Set Ω) =ᶠ[large] (v : Set Ω) := by
  constructor
  · rintro ⟨S,mem,cont⟩ u
    obtain ⟨v,o,eq⟩ := continuousOn_iff'.mp cont _ u.isOpen
    refine ⟨⟨v,o⟩,eventuallyEqSet_iff.mpr ?_⟩
    filter_upwards [mem] with x hx
    change x ∈ f ⁻¹' (u : Set Ω) ↔ x ∈ v
    simpa only [Set.mem_inter_iff,hx,and_true] using Set.ext_iff.mp eq x
  intro h
  have each (i : ℕ) (b : Bool) :
      ∃ v : V, ∀ᶠ x in large, f x i = b ↔ x ∈ v := by
    let u := (cylinder {i} (fun _ => b)).elt
    obtain ⟨v,eq⟩ := h u
    exact ⟨v,eq.mem_iff.mono fun x hx => by simpa [u] using hx⟩
  choose v eq using each
  let D := {x | ∀ i b, f x i = b ↔ x ∈ v i b}
  have d : D ∈ large :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr (eq i)
  refine ⟨D,d,continuousOn_pi.mpr fun i => continuousOn_iff.mpr ?_⟩
  intro x hx t _ mem
  refine ⟨_,(v i (f x i)).isOpen,(hx i _).mp rfl,?_⟩
  intro y hy
  change f y i ∈ t
  rwa [(hy.2 i _).mpr hy.1]

theorem ContinuousOffSmall.admissible (h : ContinuousOffSmall f) (ns : Tendsto f (ae m) (ae m)) :
    Admissible f := by
  have opens := (continuousOffSmall_iff f).mp h
  refine ⟨?_,fun u => by
    obtain ⟨v,e⟩ := opens u
    exact ⟨_,v.isOpen.isGδ,e⟩⟩
  have pulls {A : Set Ω} (cl : IsClosed A) (null : m A = 0) : Small (f ⁻¹' A) := by
    obtain ⟨v,eq⟩ := opens ⟨Aᶜ,cl.isOpen_compl⟩
    change f ⁻¹' Aᶜ =ᶠ[large] (v : Set Ω) at eq
    have t : f ⁻¹' A =ᶠ[large] (v : Set Ω)ᶜ := by
      simpa only [Set.preimage_compl,compl_compl] using eq.compl
    have z : m (f ⁻¹' A) = 0 := by
      have mem : Aᶜ ∈ ae m := mem_ae_iff.mpr (by rwa [compl_compl])
      simpa using mem_ae_iff.mp (show (f ⁻¹' A)ᶜ ∈ ae m from ns mem)
    have tiny := Small.of_closed v.isOpen.isClosed_compl
      ((measure_congr (t.symm.filter_mono ae_le_large)).trans z)
    exact (tiny.union ((subset_iff_small _ _).mp t.subset)).mono
      (fun _ hx => or_iff_not_imp_left.mpr fun bad => ⟨hx,bad⟩)
  intro B mem
  obtain ⟨F,c,sub⟩ := (show Small Bᶜ from mem)
  change Small (f ⁻¹' B)ᶜ
  rw [← Set.preimage_compl]
  apply Small.mono _ (Set.preimage_mono sub)
  rw [Set.preimage_iUnion]
  exact Small.iUnion fun i => pulls (c i).1 (c i).2

/-- One-sided preservation of observable opens. -/
theorem Pulls.opens_iff {e : L → L} (r : Pulls f e) :
    (∀ u : X, e (openSub u) ∈ Set.range openSub) ↔ ContinuousOffSmall f := by
  rw [continuousOffSmall_iff]
  constructor
  · intro h u
    obtain ⟨v,eq⟩ := h (randomMap u)
    obtain ⟨b,rfl⟩ := randomMap_surjective v
    exact ⟨b,((r.opens u).eq_iff (Rep.basic b)).mp eq.symm⟩
  intro h u
  obtain ⟨a,rfl⟩ := randomMap_surjective u
  obtain ⟨b,t⟩ := h a
  exact ⟨_,(((r.opens a).eq_iff (Rep.basic b)).mpr t).symm⟩

theorem Represents.opens_iff (r : Represents f e) :
    (∀ u : X, e (openSub u) ∈ Set.range openSub) ↔ ContinuousOffSmall f :=
  r.pulls.opens_iff

/-- Setwise preservation requires continuity in both directions. -/
theorem Represents.family_iff (r : Represents f e) (k : Represents g e.symm) :
    Set.range (e ∘ openSub) = Set.range openSub ↔
      ContinuousOffSmall f ∧ ContinuousOffSmall g := by
  rw [← r.opens_iff,← k.opens_iff]
  constructor
  · intro eq
    refine ⟨fun u => eq ▸ Set.mem_range_self (f := e ∘ openSub) u,fun u => ?_⟩
    have mem : openSub u ∈ Set.range (e ∘ openSub) := eq.symm ▸ Set.mem_range_self u
    obtain ⟨v,ev⟩ := mem
    exact ⟨v,(e.symm_apply_apply _).symm.trans (congrArg e.symm ev)⟩
  rintro ⟨a,b⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨u,rfl⟩
    exact a u
  rintro _ ⟨u,rfl⟩
  obtain ⟨v,eq⟩ := b u
  exact ⟨v,(congrArg e eq).trans (e.apply_symm_apply _)⟩

end
end CantorSpace.ClosedNull
