/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RareReconstruction

/-! # Isomorphism types of lower families presenting one order

A lower family containing every element with countable subcovers
already presents the entire lattice. Two such families are isomorphic
precisely when an automorphism of the lattice carries one onto the other.
The family itself need not be closed under countable joins.
-/

open Order
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {S T : Set L} {V : Set M}

/-- All elements admitting countable subcovers belong to this lower family. -/
structure ContainsCoverElements (S : Set L) : Prop where
  lower : IsLowerSet S
  mem : ∀ x, HasCountableSubcover x → x ∈ S

namespace ContainsCoverElements
variable (g : GeneratedByCountableSubcovers L) (h : ContainsCoverElements S)

theorem of_cover (l : IsLowerSet S) (c : ∀ R ⊆ S, R.Countable → sSup R ∈ S) (t : sSup S = ⊤) :
    ContainsCoverElements S := ⟨l,fun _ p => p.mem l c t⟩

theorem of_enlarge (t : IsLowerSet T) (s : S ⊆ T) (h : ContainsCoverElements S) :
    ContainsCoverElements T := ⟨t,fun _ p => s (h.mem _ p)⟩

def whole (L : Type*) [Coframe L] : L ≃o Set.Icc (⊥ : L) ⊤ where
  toFun x := ⟨x,bot_le,le_top⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem family (s : IsLowerSet S) : IntervalFamily S ⊥ ⊤ :=
  ⟨fun _ _ => ⟨bot_le,le_top⟩,fun _ l k => s l k⟩

def presentation (g : GeneratedByCountableSubcovers L) (h : ContainsCoverElements S) :
    TracePresentation L S where
  part := OrderEmbedding.ofMapLEIff Subtype.val fun _ _ => Iff.rfl
  ideals := (whole L).trans ((family coveredByOne_lower).enlarge (family h.lower)
    (fun _ ⟨k,l⟩ => h.lower l (h.mem _ k.property))
    ((whole L).symm.trans (BoundedJoinIdeal.orderIso g coveredByOne_lower
      coveredByOne_closed g.cover_small)) (fun _ _ => Iff.rfl))
  mem _ _ := Iff.rfl

theorem part_range (g : GeneratedByCountableSubcovers L) (h : ContainsCoverElements S)
    (x : L) : x ∈ Set.range (presentation g h).part ↔ x ∈ S := by
  refine ⟨?_,fun a => ⟨⟨_,a⟩,rfl⟩⟩
  rintro ⟨q,rfl⟩
  exact q.property

variable (b : GeneratedByCountableSubcovers M) (k : ContainsCoverElements V)

def extend (g : GeneratedByCountableSubcovers L) (b : GeneratedByCountableSubcovers M)
    (h : ContainsCoverElements S) (k : ContainsCoverElements V) (e : S ≃o V) : L ≃o M :=
  (presentation g h).extend (presentation b k) e

theorem extend_apply (e : S ≃o V) (p : S) : extend g b h k e p.val = (e p).val :=
  (presentation g h).extend_part (presentation b k) e p

theorem orbit (g : GeneratedByCountableSubcovers L) (b : GeneratedByCountableSubcovers M)
    (h : ContainsCoverElements S) (k : ContainsCoverElements V) :
    Nonempty (S ≃o V) ↔ ∃ e : L ≃o M, ∀ x, x ∈ S ↔ e x ∈ V := by
  constructor
  · rintro ⟨e⟩
    refine ⟨extend g b h k e,fun x => ⟨fun p => ?_,fun t => ?_⟩⟩
    · rw [show extend g b h k e x = _ from extend_apply g h b k e ⟨_,p⟩]
      exact Subtype.property _
    obtain ⟨p,l⟩ := e.surjective ⟨_,t⟩
    have a : p.val = x := (extend g b h k e).injective
      ((extend_apply g h b k e p).trans (congrArg Subtype.val l))
    exact a ▸ p.property
  rintro ⟨e,l⟩
  exact ⟨(presentation g h).restrict (presentation b k) e (by
    intro x
    rw [part_range,part_range,l])⟩

theorem distinct (g : GeneratedByCountableSubcovers L)
    (h : ContainsCoverElements S) (k : ContainsCoverElements T)
    (s : ∀ (e : L ≃o L) x, x ∈ S ↔ e x ∈ S) (d : S ≠ T) :
    ¬ Nonempty (S ≃o T) := by
  intro n
  obtain ⟨e,r⟩ := (orbit g g h k).mp n
  apply d
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  exact (s e y).symm.trans (r y)

end ContainsCoverElements
end Order
end
