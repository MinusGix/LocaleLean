/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PiecewiseMaps
import LocaleLean.Integration.StreamMaps

/-! # Relative continuity in stream coordinates

Visibility on a represented region means simultaneous continuity
on that representative intersected with one conull Gδ. It is enough
to take the countable intersection of the bit conditions.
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
variable {f g : (ℕ → Bool) → (ℕ → Bool)} {F : L → L} {S A : Set Ω}

theorem continuous_piece_iff (S : Set Ω) (f : Ω → Ω) :
    (∃ D ∈ large, ContinuousOn f (D ∩ S)) ↔
    ∀ u : V, ∃ v : V, f ⁻¹' (u : Set Ω) ∩ S =ᶠ[large] (v : Set Ω) ∩ S := by
  constructor
  · rintro ⟨D,t,h⟩ u
    obtain ⟨v,o,e⟩ := continuousOn_iff'.mp h _ u.isOpen
    refine ⟨⟨v,o⟩,eventuallyEqSet_iff.mpr ?_⟩
    filter_upwards [t] with x hx
    change x ∈ f ⁻¹' (u : Set Ω) ∩ S ↔ x ∈ v ∩ S
    simpa only [Set.mem_inter_iff,hx,true_and] using Set.ext_iff.mp e x
  intro h
  have each (i : ℕ) (b : Bool) :
      ∃ v : V, ∀ᶠ x in large, x ∈ S → (f x i = b ↔ x ∈ v) := by
    let u := (cylinder {i} (fun _ => b)).elt
    obtain ⟨v,eq⟩ := h u
    exact ⟨v,eq.mem_iff.mono fun x hx k => by simpa [u,k] using hx⟩
  choose v e using each
  let D := {x | ∀ i b, x ∈ S → (f x i = b ↔ x ∈ v i b)}
  have d : D ∈ large :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr (e i)
  refine ⟨D,d,continuousOn_pi.mpr fun i => continuousOn_iff.mpr ?_⟩
  intro x hx t _ mem
  refine ⟨_,(v i (f x i)).isOpen,(hx.1 i _ hx.2).mp rfl,?_⟩
  intro y hy
  change f y i ∈ t
  rwa [(hy.2.1 i _ hy.2.2).mpr hy.1]

theorem Pulls.visible_iff {Z : L} (h : Pulls f F) (r : Rep A Z) :
    VisibleOn F Z ↔ ∃ D ∈ large, ContinuousOn f (D ∩ A) := by
  rw [continuous_piece_iff]
  constructor
  · intro t u
    obtain ⟨x,e⟩ := t (randomMap u)
    obtain ⟨v,rfl⟩ := randomMap_surjective x
    exact ⟨v,(((h.opens u).inter r).eq_iff ((Rep.basic v).inter r)).mp e⟩
  intro t y
  obtain ⟨u,rfl⟩ := randomMap_surjective y
  obtain ⟨v,e⟩ := t u
  exact ⟨_,(((h.opens u).inter r).eq_iff ((Rep.basic v).inter r)).mpr e⟩

/-- Countably many closed pieces on one large domain. -/
def PiecewiseOffSmall (f : Ω → Ω) :=
  ∃ D ∈ large, ∃ C : ℕ → Set Ω, (∀ i, IsClosed (C i)) ∧ D ⊆ ⋃ i, C i ∧
    ∀ i, ContinuousOn f (D ∩ C i)

theorem Pulls.piecewise (h : Pulls f F) : PiecewiseOffSmall f := by
  let := LocaleLean.Integration.ClopenGenerated.regular random_clopen_cover
  obtain ⟨u,k,t⟩ := continuous_partition random_fitted randomValuation_faithful
    random_basis h.coframe
  choose v e using (fun i => randomMap_surjective (u i))
  have r (i) : Rep (v i : Set Ω) (openSub (u i)) := e i ▸ Rep.basic (v i)
  have m' : (⋃ i, (v i : Set Ω)ᶜ) ∈ large := by
    change Small (⋃ i, (v i : Set Ω)ᶜ)ᶜ
    rw [Set.compl_iUnion]
    simp only [compl_compl]
    exact (Rep.iInter r).bot_iff.mp k.cover
  choose D d q using (fun i =>
    (h.visible_iff ((r i).compl (openSub_isCompl_closedSub _))).mp (t i))
  exact ⟨(⋂ i, D i) ∩ (⋃ i, (v i : Set Ω)ᶜ),inter_mem (countable_iInter_mem.mpr d) m',
    fun i => (v i : Set Ω)ᶜ,fun i => (v i).isOpen.isClosed_compl,Set.inter_subset_right,
    fun i => (q i).mono fun _ x => ⟨Set.mem_iInter.mp x.1.1 i,x.2⟩⟩

end
end CantorSpace.ClosedNull
