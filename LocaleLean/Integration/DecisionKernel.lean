/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DecisionBasis

/-! # Countably witnessed complementary constraints reflect

Above a complemented cut that admits every subdecision, countably
many constraints suffice in the target. Disjoint refinement gives
a partition sum which lifts through the embedded Boolean algebra.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
variable {D E : Set (Clopen M)} {g : BoundedLatticeHom (Clopen L) (Clopen M)}
  (i : Function.Injective g) (p : DecisionBasis (Set.range g))

namespace PartitionSum

theorem map_before (f : ℕ → Clopen L) (n : ℕ) :
    g (before f n) = before (g ∘ f) n := by
  induction n with
  | zero => exact map_bot g
  | succ n h => rw [before,before,map_sup,h]; rfl

theorem map_refine (f : ℕ → Clopen L) (a : Clopen L) :
    g ∘ refineSeq f a = refineSeq (g ∘ f) (g a) := by
  funext n
  simp only [Function.comp_apply,refineSeq,map_inf,map_compl',map_before]

theorem select_refine {ι : Type*} [Nonempty ι] {a : Clopen M} (f : ι → Clopen M)
    (c : HasCountableMeetWitness a.compl) (h : (⨅ j, (f j).compl) ≤ a.compl) :
    ∃ z : ℕ → ι, RegionsCover (refineSeq (f ∘ z) a) a := by
  let u := fun d => (f d).compl
  obtain ⟨S,k,n,t,r⟩ := c _ (Set.range_nonempty u) (fun y l =>
    (le_iInf (fun j => l (Set.mem_range_self j))).trans h)
  obtain ⟨w,e⟩ := t.exists_eq_range n
  subst S
  choose z q using (fun j => show ∃ d, u d = w j from k (Set.mem_range_self j))
  refine ⟨z,refine_cover _ _ fun Y d => r _ ?_⟩
  rintro _ ⟨j,rfl⟩
  rw [← q]
  exact d j

end PartitionSum

namespace DecisionBasis
open PartitionSum

theorem select {x : L} {a : Clopen L} (c : HasCountableMeetWitness (g a).compl)
    (h : onCoframe g x ≤ (g a).compl) :
    ∃ f : ℕ → Clopen L, (∀ n, f n ∈ avoided x) ∧
      RegionsCover (g ∘ refineSeq f a) (g a) := by
  have : Nonempty (avoided x) := ⟨⟨⊥,le_top⟩⟩
  obtain ⟨z,d⟩ := select_refine (fun t : avoided x => g t.val) c h
  exact ⟨fun n => (z n).val,fun n => (z n).property,by rw [map_refine]; exact d⟩

variable (s : PartitionSound L)

include i s in
theorem reflect_constraint {a : Clopen L} (c : HasCountableMeetWitness (g a).compl)
    (k : Set.Iic (g a) ⊆ Set.range g) (x : L) :
    onCoframe g x ≤ (g a).compl ↔ x ≤ a.compl := by
  constructor
  · intro h
    obtain ⟨f,m,u⟩ := select c h
    exact (s (reflect_sum i k (refine_pair f a) u) x).mpr fun n =>
      avoided_lower x (refine_le _ _ _) (m n)
  intro h
  exact (le_onCoframe.mp (le_refl (onCoframe g x))) h

/-- The largest region forced to vanish is made from the tests that
lift without acquiring extra subdecisions. -/
def base (g : BoundedLatticeHom (Clopen L) (Clopen M)) :=
  avoidAll {a | HasCountableMeetWitness (g a).compl ∧ Set.Iic (g a) ⊆ Set.range g}

include i p s in
theorem kill (x : L) : onCoframe g x = ⊥ ↔ x ≤ base g := by
  rw [← le_bot_iff,p.test,base,le_avoidAll]
  exact ⟨fun h a w => (reflect_constraint i s w.1 w.2 x).mp (h _ w.1 w.2 bot_le),
    fun h a c t _ => (reflect_constraint i s c t x).mpr (h a ⟨c,t⟩)⟩

end DecisionBasis

end Order
end
