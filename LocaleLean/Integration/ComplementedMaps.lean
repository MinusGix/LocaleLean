/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ComplementedReconstruction
import LocaleLean.SigmaSublocale.CoframeMaps

/-! # Which Boolean maps extend to coframe maps?

All that is required is preservation of those disjoint countable
covers which are genuine in the coframe. The source has a complemented
basis and admits countable selection for meets equal to bottom.
-/

open LocaleLean.Integration

namespace Order
variable {L : Type*} [Coframe L]
variable {K : Type*} [Coframe K]
  {g : BoundedLatticeHom (Clopen L) (Clopen K)}
  {F G : L → K}
noncomputable section

/-- The disjoint cover relations required of a map on complemented regions. -/
def RespectsCovers (g : BoundedLatticeHom (Clopen L) (Clopen K)) : Prop :=
  ∀ f a, Pairwise (fun i j => Disjoint (f i) (f j)) → RegionsCover f a →
    RegionsCover (g ∘ f) (g a)

/-- Extend a Boolean map by the meet presentation. -/
def onCoframe (g : BoundedLatticeHom (Clopen L) (Clopen K)) (A : L) :=
  ⨅ c : avoided A, (g c.val).compl

theorem le_onCoframe {A : L} {B : K} :
    B ≤ onCoframe g A ↔ avoided A ⊆ g ⁻¹' avoided B :=
  ⟨fun h c t => h.trans (iInf_le _ (⟨c,t⟩ : avoided A)),fun h =>
    le_iInf fun c => h c.property⟩

theorem onCoframe_mono (g : BoundedLatticeHom (Clopen L) (Clopen K)) :
    Monotone (onCoframe g) :=
  fun _ _ h => le_onCoframe.mpr ((avoided_antitone h).trans (le_onCoframe.mp le_rfl))

theorem onCoframe_compl (g : BoundedLatticeHom (Clopen L) (Clopen K)) (a : Clopen L) :
    onCoframe g a.compl = (g a).compl := by
  refine le_antisymm (le_onCoframe.mp le_rfl (show a ∈ avoided a.compl from le_rfl))
    (le_onCoframe.mpr fun c e => ?_)
  exact (show (g a)ᶜ ≤ (g c)ᶜ from compl_le_compl_iff_le.mpr
    (OrderHomClass.mono g (compl_le_compl_iff_le.mp (show aᶜ ≤ cᶜ from e))))

theorem onCoframe_elt (g : BoundedLatticeHom (Clopen L) (Clopen K)) (a : Clopen L) :
    onCoframe g a.elt = (g a).elt := by
  simpa only [Clopen.compl_compl_field, map_compl'] using onCoframe_compl g aᶜ

theorem onCoframe_sup (g : BoundedLatticeHom (Clopen L) (Clopen K)) (A B : L) :
    onCoframe g (A ⊔ B) = onCoframe g A ⊔ onCoframe g B := by
  refine le_antisymm ?_ (sup_le ((onCoframe_mono g) le_sup_left)
    ((onCoframe_mono g) le_sup_right))
  unfold onCoframe
  rw [iInf_sup_eq]
  apply le_iInf
  intro c
  rw [sup_iInf_eq]
  apply le_iInf
  intro d
  have h : c.val ⊓ d.val ∈ avoided (A ⊔ B) := sup_le
    (le_trans c.property le_sup_left) (le_trans d.property le_sup_right)
  have e := (le_onCoframe (g := g) (A := A ⊔ B)).mp le_rfl h
  change onCoframe g (A ⊔ B) ≤ (g (c.val ⊓ d.val)).compl at e
  rw [map_inf] at e
  exact e

theorem RespectsCovers.adjoint (h : RespectsCovers g) (basis : ComplementedBasis L)
    (small : CountableMeetsAt (⊥ : L)) (A : L) (B : K) :
    B ≤ onCoframe g A ↔ avoidAll (g ⁻¹' avoided B) ≤ A := by
  rw [le_onCoframe]
  have e : avoided (avoidAll (g ⁻¹' avoided B)) = g ⁻¹' avoided B := by
    apply avoided_avoidAll small (fun _ _ d t => avoided_lower B (OrderHomClass.mono g d) t)
    · change g ⊥ ∈ avoided B
      rw [map_bot]
      exact le_top
    exact fun f a p w => (h f a p w B).mpr
  refine ⟨fun k => ?_,fun k => (avoided_antitone k).trans e.subset⟩
  rw [← avoidAll_avoided basis A]
  exact le_avoidAll.mpr fun _ m => le_avoidAll.mp le_rfl _ (k m)

theorem RespectsCovers.coframe (h : RespectsCovers g) (basis : ComplementedBasis L)
    (small : CountableMeetsAt (⊥ : L)) : IsCoframeMap (onCoframe g) where
  map_bot := by simpa only [Clopen.coe_bot,map_bot] using onCoframe_elt g ⊥
  map_sup := onCoframe_sup g
  map_sInf S := by
    refine le_antisymm (le_sInf ?_) ((h.adjoint basis small _ _).mpr (le_sInf ?_))
    · rintro _ ⟨a,m,rfl⟩
      exact onCoframe_mono g (sInf_le m)
    exact fun a m => (h.adjoint basis small a _).mp (sInf_le (Set.mem_image_of_mem _ m))

theorem IsCoframeMap.clopen_ext (basis : ComplementedBasis L)
    (h : IsCoframeMap F) (k : IsCoframeMap G)
    (e : ∀ a : Clopen L, F a.elt = G a.elt) : F = G := by
  funext A
  rw [← avoidAll_avoided basis A]
  unfold avoidAll
  rw [h.map_iInf,k.map_iInf]
  exact iInf_congr fun c => e c.valᶜ

theorem IsCoframeMap.respects (h : IsCoframeMap F)
    (e : ∀ a : Clopen L, F a.elt = (g a).elt) : RespectsCovers g := by
  have t (a : Clopen L) : F a.compl = (g a).compl :=
    (h.isCompl a.isCompl').right_unique (by rw [e]; exact (g a).isCompl')
  intro f a _ k
  apply RegionsCover.iff_meet.mpr
  simp only [Function.comp_apply,← t,← h.map_iInf,RegionsCover.iff_meet.mp k]

end
end Order
