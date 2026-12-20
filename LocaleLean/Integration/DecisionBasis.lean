/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UpperAgreement

/-! # Recognizing the possible markings of an upper interval

A Boolean subalgebra of the complemented order gives enough local
decisions when the following cuts separate. The complement has countable
meet witnesses, and every complemented subcut is in the subalgebra.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}

/-- Separation by complemented constraints admitting countable witness
selection and whose complementary cuts carry all decisions. -/
def DecisionBasis (D : Set (Clopen M)) : Prop :=
  ∀ y z : M, (∀ d : Clopen M, HasCountableMeetWitness d.compl →
    Set.Iic d ⊆ D → z ≤ d.compl → y ≤ d.compl) → y ≤ z

variable {D E : Set (Clopen M)} {g : BoundedLatticeHom (Clopen L) (Clopen M)}
  (i : Function.Injective g) (p : DecisionBasis (Set.range g))

theorem DecisionBasis.mono (d : DecisionBasis D) (l : D ⊆ E) : DecisionBasis E :=
  fun y z t => d y z fun c h k => t c h (k.trans l)

theorem DecisionBasis.basis (d : DecisionBasis D) : ComplementedBasis M :=
  fun y z t => d y z fun c _ _ => t c.compl ⟨_,c.isCompl'.symm⟩

namespace DecisionBasis

include i in
theorem reflects {a b : Clopen L} : g a ≤ g b ↔ a ≤ b :=
  ⟨fun h => inf_eq_left.mp (i ((map_inf g _ _).trans (inf_eq_left.mpr h))),
    fun l => OrderHomClass.mono g l⟩

include p in
theorem test (y z : M) :
    y ≤ z ↔ ∀ a : Clopen L, HasCountableMeetWitness (g a).compl →
      Set.Iic (g a) ⊆ Set.range g → z ≤ (g a).compl → y ≤ (g a).compl := by
  refine ⟨fun l _ _ _ h => l.trans h,fun t => p y z ?_⟩
  intro d c v
  obtain ⟨a,rfl⟩ := v (Set.self_mem_Iic (a := d))
  exact t a c v

include p i in
theorem lub {S : Set (Clopen L)} {a : Clopen L} (h : IsLUB S a) :
    IsLUB (g '' S) (g a) := by
  refine ⟨?_,fun d b => (p.test (g a).elt d.elt).mpr ?_⟩
  · rintro _ ⟨x,m,rfl⟩
    exact OrderHomClass.mono g (h.1 m)
  intro c _ _ l
  change g a ≤ (g c)ᶜ
  rw [← map_compl',reflects i]
  apply h.2
  intro x m
  rw [← reflects i,map_compl']
  exact le_trans (b (Set.mem_image_of_mem _ m)) (show d ≤ (g c)ᶜ from l)

include i p in
theorem partitions : PreservesPartitions g := by
  intro f a h
  refine ⟨fun j k n => (h.pair n).map g,?_,fun S => ?_⟩
  · rw [Set.range_comp]
    exact p.lub i h.lub
  obtain ⟨x,l⟩ := h.sub S
  rw [Set.image_comp]
  exact ⟨_,p.lub i l⟩

include i in
/-- Reflection needs only the marked cuts under the proposed sum. -/
theorem reflect_sum {f : ℕ → Clopen L} {a : Clopen L}
    (d : Set.Iic (g a) ⊆ Set.range g)
    (t : Pairwise (fun j k => Disjoint (f j) (f k)))
    (h : RegionsCover (g ∘ f) (g a)) : PartitionSum f a := by
  have k := h.partition (fun j l n => (t n).map g)
  refine ⟨t,IsLUB.of_image (reflects i) (by rw [← Set.range_comp]; exact k.lub),fun S => ?_⟩
  obtain ⟨x,l⟩ := k.sub S
  have z : x ≤ g a := l.2 (Set.image_subset_range _ _ |>.trans
    (show Set.range (g ∘ f) ⊆ Set.Iic (g a) from k.lub.1))
  obtain ⟨y,rfl⟩ := d z
  exact ⟨y,IsLUB.of_image (reflects i) (by rw [← Set.image_comp]; exact l)⟩

end DecisionBasis
end Order
end
