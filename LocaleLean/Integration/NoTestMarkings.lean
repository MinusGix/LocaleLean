/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ReflectPartitionSums
import LocaleLean.Integration.UpperRecognition

/-! # Locating a base with no nonempty exact piece

The additional test on a marking is reflection of partition sums.
Any lift out of a base satisfying this condition is an order embedding.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
open IntervalWitness
variable {D E : Set (Clopen M)} (b : ComplementedBasis L)
  (j : Frame.IsLindelof Lᵒᵈ) (v : CountableHitTests L)
open IsCoframeMap

def NoTest (A : L) := ∀ x ≤ A, RelativeTests x ⊤ → x = ⊥

theorem IntervalWitness.noTest_iff (e : Set.Icc A ⊤ ≃o M)
    (s : PartitionSound L) (t : PartitionSound M) :
    NoTest A ↔ ReflectsSums (coframe le_top e).clopens := by
  rw [(coframe le_top e).reflect_iff s t]
  exact ⟨fun h x k l => h x ((upper_kill e x).mp l) k,
    fun h x l k => h x k ((upper_kill e x).mpr l)⟩

theorem NoTest.rare (u : NoTest A) (b : ComplementedBasis L) : IsRare A := by
  intro x l
  apply b
  rintro c ⟨a,h⟩ k
  have r := h.symm.le_sup_right_iff_inf_left_le.mp (l.trans (sup_le_sup le_rfl k))
  rw [top_inf_eq] at r
  apply h.le_left_iff.mpr
  rw [u a r ⟨fun _ => a,fun _ => ⟨_,h.symm⟩,by simp⟩]
  exact disjoint_bot_right

include b j v in
theorem Markings.noTest :
    (∃ A : L, NoTest A ∧ ∃ e : Set.Icc A ⊤ ≃o M, decisions e = D) ↔
      CountableHitTests M ∧ DecisionBasis D ∧
        ∃ g : BoundedLatticeHom (Clopen L) (Clopen M), Function.Injective g ∧
          Set.range g = D ∧ ReflectsSums g := by
  constructor
  · rintro ⟨A,h,e,rfl⟩
    have t := (comparison le_top e).hits (coframe le_top e) (onto le_top e) b v
    exact ⟨t,decision_basis e b j,(coframe le_top e).clopenHom,
      (coframe le_top e).clopens_injective (upper_support e (h.rare b)),rfl,
      (noTest_iff e v.sound t.sound).mp h⟩
  rintro ⟨t,p,g,i,rfl,k⟩
  have a := countableMeets_of_dual j
  let e := p.realize i b a v.sound t.sound
  have w : (coframe le_top e).clopens = g :=
    funext fun c => Clopen.ext (p.marking i b a v.sound t.sound c)
  refine ⟨_,(noTest_iff e v.sound t.sound).mpr ?_,e,congrArg Set.range w⟩
  rwa [w]

end Order
end

open Order LocaleLean.Integration
noncomputable section
namespace Order.IntervalWitness
variable {L M : Type*} [Coframe L] [Coframe M] {A : L} {B : M}
  (e : Set.Icc A ⊤ ≃o Set.Icc B ⊤)
  (r : IsRare B) (k : NoBoundary B) (b : ComplementedBasis L)
  (a : CountableMeetsAt (⊥ : L)) (s : PartitionSound M)
variable {F : L → M}

include b in
theorem injective (n : NoTest A) (h : Lifts e F) (d : CountableMeetsAt (⊥ : M)) :
    Function.Injective F := by
  apply (h.1.injective_iff_tests b d).mpr
  intro x t l
  apply n x _ t
  have w : intervalProjection (le_top (a := A)) x ≤
      intervalProjection (le_top (a := A)) ⊥ := by
    rw [← e.le_iff_le,← h.2,← h.2,l,h.1.map_bot]
  simpa using (intervalProjection_le _ _ _).mp w

theorem noTest_source (n : NoTest B) (h : Lifts e F) (i : Function.Injective F) :
    NoTest A := by
  rintro x l ⟨c,k,rfl⟩
  have w : F (⊤ ⊓ ⨅ j, c j) ≤ B := by
    have d := (intervalProjection_le (le_top (a := A)) _ ⊥).mpr
      ((inf_le_left.trans l).trans le_sup_left)
    have u := e.monotone d
    rw [← h.2,← h.2,h.1.map_bot,intervalProjection_le] at u
    simpa using u
  apply i
  rw [h.1.map_bot]
  refine n _ w ⟨fun j => F (c j),?_,by rw [h.1.map_inf,h.1.map_top,h.1.map_iInf]⟩
  intro j
  obtain ⟨_,r⟩ := k j
  exact ⟨_,h.1.isCompl r⟩

end Order.IntervalWitness
end
