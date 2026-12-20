/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UpperDecisions

/-! # Testing a coframe map for injectivity using only exact regions

If meets equal to bottom in the target have countable witnesses, every
vanishing region admits a vanishing countable test as an envelope.
Complemented separation promotes detection of zero to injectivity.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
namespace IsCoframeMap
variable (m : IsCoframeMap F) (b : ComplementedBasis L)
  (s : PartitionSound L) (t : PartitionSound M)

/-- The kernel contains no nonzero countable meet of complemented elements. -/
def DetectsTests (F : L → M) : Prop :=
  ∀ x : L, RelativeTests x ⊤ → F x = ⊥ → x = ⊥

include m b in
theorem kernel_envelope (d : CountableMeetsAt (⊥ : M)) (x : L) (k : F x = ⊥) :
    ∃ y, x ≤ y ∧ RelativeTests y ⊤ ∧ F y = ⊥ := by
  let g (c : Clopen L) := F c.compl
  have h : IsGLB (g '' avoided x) ⊥ := by
    refine ⟨fun _ _ => bot_le,fun z t => ?_⟩
    apply le_trans _ k.le
    rw [← avoidAll_avoided b x,avoidAll,m.map_iInf]
    exact le_iInf fun c => t (Set.mem_image_of_mem g c.property)
  obtain ⟨S,u,c,l⟩ := d _ h
  obtain ⟨w,e⟩ := (c.insert (g ⊥)).exists_eq_range (Set.insert_nonempty _ _)
  have t : Set.range w ⊆ g '' avoided x := e ▸ Set.insert_subset ⟨⊥,le_top,rfl⟩ u
  choose f a p using fun i => show ∃ c ∈ avoided x, g c = w i from t (Set.mem_range_self i)
  let v (i) := (f i).compl
  refine ⟨⨅ i, v i,le_iInf fun i => a i,
    ⟨v,fun i => ⟨_,(f i).isCompl'.symm⟩,(top_inf_eq _).symm⟩,bot_unique (l.2 ?_)⟩
  intro z j
  obtain ⟨i,rfl⟩ : z ∈ Set.range w := e ▸ Set.mem_insert_of_mem _ j
  rw [← p]
  exact m.mono (iInf_le v i)

include m b in
theorem injective_iff_tests (d : CountableMeetsAt (⊥ : M)) :
    Function.Injective F ↔ DetectsTests F := by
  refine ⟨fun j x _ k => j (k.trans m.map_bot.symm),fun h => ?_⟩
  have z (x) : F x = ⊥ ↔ x ≤ ⊥ := by
    refine ⟨fun k => ?_,fun k => (congrArg F (bot_unique k)).trans m.map_bot⟩
    obtain ⟨y,l,p,t⟩ := m.kernel_envelope b d x k
    exact l.trans (h y p t).le
  have w (x y) : F x ≤ F y ↔ x ≤ y := by
    rw [m.upper_of_kernel b z,inf_top_eq,bot_sup_eq]
  exact fun x y l => le_antisymm ((w x y).mp l.le) ((w y x).mp l.ge)

end IsCoframeMap
end Order
end
