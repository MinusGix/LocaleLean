/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PastingDecisions
import LocaleLean.Integration.UpperMarkings
import LocaleLean.Integration.LiftCoframeMaps

/-! # A marking admits all pastes along an earlier marking's partitions -/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
open IntervalWitness
namespace Markings
variable {D E : Set (Clopen M)} {x y : Clopen M}
variable (b : ComplementedBasis L) (a : CountableMeetsAt (⊥ : L)) (s : PartitionSound L)
  (m : IsCoframeMap F)

theorem inf_mem (w : E ∈ Markings L M) (p : x ∈ E) (q : y ∈ E) : x ⊓ y ∈ E := by
  obtain ⟨g,-,rfl⟩ := copy w
  obtain ⟨u,rfl⟩ := p
  obtain ⟨v,rfl⟩ := q
  exact ⟨_,map_inf g u v⟩

theorem sup_mem (w : E ∈ Markings L M) (p : x ∈ E) (q : y ∈ E) : x ⊔ y ∈ E := by
  obtain ⟨g,-,rfl⟩ := copy w
  obtain ⟨u,rfl⟩ := p
  obtain ⟨v,rfl⟩ := q
  exact ⟨_,map_sup g u v⟩

theorem bot_mem (w : E ∈ Markings L M) : ⊥ ∈ E := by
  obtain ⟨g,-,rfl⟩ := copy w
  exact ⟨_,map_bot g⟩

theorem on_top {f : ℕ → Clopen L} (c : RegionsCover f ⊤)
    (p : Pairwise (fun i j => Disjoint (f i) (f j))) :
    RegionsCover (m.clopenHom ∘ f) ⊤ := by
  have v : RespectsCovers m.clopenHom := m.respects (fun _ => rfl)
  simpa only [map_top] using v _ _ p c

include b a s in
theorem paste (w : E ∈ Markings L M) (k : Set.range m.clopens ⊆ E)
    {f : ℕ → Clopen L} (c : RegionsCover f ⊤)
    (p : Pairwise (fun i j => Disjoint (f i) (f j)))
    (z : ℕ → Clopen M) (l : ∀ i, z i ∈ E) :
    ∃ y ∈ E, ∀ i, y ⊓ m.clopenHom (f i) = z i ⊓ m.clopenHom (f i) := by
  obtain ⟨A,r,e,rfl⟩ := w
  let q := coframe le_top e
  have t := (m.through_iff q (upper_support e r) b a s).mpr (by
    intro u
    obtain ⟨v,h⟩ := k (Set.mem_range_self u)
    exact ⟨v,congrArg Clopen.elt h⟩)
  obtain ⟨H,⟨h,d⟩,-⟩ := t
  have u (i) : ∃ v, q.clopenHom v = z i := l i
  choose v eq using u
  have t (i) : q.clopenHom (h.clopenHom (f i)) = m.clopenHom (f i) :=
    Clopen.ext (congrFun d (f i).elt)
  obtain ⟨x,g⟩ := (on_top h c p).paste (fun _ _ n => (p n).map h.clopenHom) v
  refine ⟨q.clopenHom x,Set.mem_range_self x,fun i => ?_⟩
  rw [← t,← eq,← map_inf,← map_inf]
  exact congrArg q.clopenHom (g i)

include b a s in
theorem paste_mem (w : E ∈ Markings L M) (k : Set.range m.clopens ⊆ E)
    {f : ℕ → Clopen L} (c : RegionsCover f ⊤)
    (p : Pairwise (fun i j => Disjoint (f i) (f j))) (z : Clopen M)
    (l : ∀ i, z ⊓ m.clopenHom (f i) ∈ E) : z ∈ E := by
  obtain ⟨y,u,h⟩ := paste b a s m w k c p _ l
  have e : y = z := (on_top m c p).ext (fun i => (h i).trans (by
    simp only [Function.comp_apply,inf_assoc,inf_idem]))
  exact e ▸ u

end Markings
end Order
end
