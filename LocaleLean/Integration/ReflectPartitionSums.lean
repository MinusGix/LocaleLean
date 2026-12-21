/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExactKernels

/-! # Exact detection is equivalent to reflection of Boolean partition sums -/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
namespace IsCoframeMap
variable (m : IsCoframeMap F) (b : ComplementedBasis L)
  (s : PartitionSound L) (t : PartitionSound M)

/-- Reflect the sums of disjoint sequences admitting every subjoin. -/
def ReflectsSums {C D : Type*} [PartialOrder C] [PartialOrder D] [OrderBot C] [OrderBot D]
    (g : C → D) : Prop :=
  ∀ ⦃f : ℕ → C⦄ ⦃a⦄, PartitionSum (g ∘ f) (g a) → PartitionSum f a

variable {f : ℕ → Clopen L} {a : Clopen L}

include m in
theorem reflect_constraints (h : DetectsTests F) (u : L) (k : RelativeTests u ⊤)
    (p : F u ≤ F a.compl) : u ≤ a.compl := by
  apply a.isCompl'.le_right_iff.mpr
  apply disjoint_iff.mpr
  exact h _ (k.cut ⟨_,a.isCompl'⟩) (by
    rw [m.map_inf]
    exact ((m.isCompl a.isCompl').symm.disjoint.mono_left p).eq_bot)

include m in
theorem reflect_clopen_le (h : DetectsTests F) {c : Clopen L}
    (p : m.clopens c ≤ m.clopens a) : c ≤ a :=
  m.reflect_constraints (a := aᶜ) h c.elt
    ⟨fun _ => c.elt,fun _ => ⟨_,c.isCompl'⟩,by simp⟩ p

include m t in
theorem reflects_sums (h : DetectsTests F) : ReflectsSums m.clopens := by
  intro f a k
  have z := t k
  refine RegionsCover.partition ?_ (fun i j n => ?_)
  · intro y
    refine ⟨fun l i => l.trans (show aᶜ ≤ (f i)ᶜ from
      compl_le_compl_iff_le.mpr (m.reflect_clopen_le h (z.le i))),fun l => ?_⟩
    let v := ⨅ i, (f i).compl
    refine (show y ≤ v from le_iInf l).trans (m.reflect_constraints h v
      ⟨fun i => (f i).compl,fun i => ⟨_,(f i).isCompl'.symm⟩,(top_inf_eq _).symm⟩ ?_)
    exact (z _).mpr fun i => m.mono (iInf_le _ i)
  apply disjoint_iff.mpr
  apply bot_unique
  apply m.reflect_clopen_le h
  change m.clopenHom (f i ⊓ f j) ≤ m.clopenHom ⊥
  rw [InfHomClass.map_inf,BotHomClass.map_bot]
  exact (k.pair n).le_bot

open PartitionSum in
include m s in
theorem detects_tests (h : ReflectsSums m.clopens) : DetectsTests F := by
  rintro x ⟨c,d,rfl⟩ l
  rw [top_inf_eq] at l ⊢
  choose a k using d
  let f (i) : Clopen L := ⟨_,_,(k i).symm⟩
  have p := refine_pair f ⊤
  have q : RegionsCover (m.clopens ∘ refineSeq f ⊤) (m.clopens ⊤) := by
    change RegionsCover (m.clopenHom ∘ refineSeq f ⊤) (m.clopenHom ⊤)
    rw [map_refine]
    apply refine_cover
    intro y r
    change y ≤ F ⊥
    rw [m.map_bot,← l,m.map_iInf]
    exact le_iInf r
  have t := s (h (q.partition (fun i j n => (p n).map m.clopenHom)))
  exact bot_unique ((t _).mpr fun i => avoided_lower _
    (refine_le _ _ _) (show _ ∈ avoided (⨅ i, c i) from iInf_le c i))

include m s t in
theorem reflect_iff : ReflectsSums m.clopens ↔ DetectsTests F :=
  ⟨m.detects_tests s,m.reflects_sums t⟩

include m b s t in
theorem injective_iff_reflect (d : CountableMeetsAt (⊥ : M)) :
    Function.Injective F ↔ ReflectsSums m.clopens :=
  (m.injective_iff_tests b d).trans (m.reflect_iff s t).symm

end IsCoframeMap
end Order
end
