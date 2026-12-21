/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.BooleanOrder

/-! # Recovering inclusion from Boolean compatibility

With no nonempty closed Boolean part, the sole binary test
"is their union Boolean?" determines the order on Boolean
sublocales. This then determines the original σ-frame.
-/

open Order
noncomputable section
namespace SigmaSublocale.BooleanOrder
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  (p : SigmaFrame.HasPrincipalIdeals X) (f : IsFitted X)
  (n : ∀ v : X, IsBoolean (closedSub v) → v = ⊤)
local notation "B" => BooleanOrder X

def compatible (a b : B) : Prop := IsBoolean (a.val ⊔ b.val)

theorem compatible_iff (a b : B) : compatible a b ↔ ∃ c : B, a ≤ c ∧ b ≤ c :=
  ⟨fun h => ⟨⟨_,h⟩,le_sup_left (α := SigmaSublocale X),le_sup_right (α := SigmaSublocale X)⟩,by
    rintro ⟨c,l,r⟩
    exact c.property.mono (sup_le l r)⟩

theorem compatible.symm {a b : B} (h : compatible a b) : compatible b a := by
  unfold compatible
  rw [sup_comm]
  exact h

theorem compatible_refl (a : B) : compatible a a :=
  (compatible_iff _ _).mpr ⟨a,le_rfl,le_rfl⟩

theorem separated {u v : X} (s : u ⊔ v = ⊤) (a : B) (l : a.val ≤ closedSub u) :
    compatible (piece p v) a := by
  obtain ⟨w,rfl⟩ := piece_onto p a
  have t := (ClearOrder.zero (SigmaIdeal.principal w) _).mp l
  have k := SigmaIdeal.self_mem_principal v
  let c := ClearOrder.entry (SigmaIdeal.principal w ⊓ SigmaIdeal.principal v)
  refine (compatible_iff _ _).mpr ⟨(clears p).symm c,?_,?_⟩
  · change ClearOrder.entry _ ≤ ClearOrder.entry _
    rw [inf_comm]
    exact ClearOrder.separated k t ((sup_comm _ _).trans s)
  exact ClearOrder.separated t k s

theorem compatible_sub {a b : B} (h : compatible a b) {c : B} (l : c ≤ a) :
    compatible c b :=
  (show IsBoolean (a.val ⊔ b.val) from h).mono (sup_le_sup l le_rfl)

include f in
theorem le_of_compatible {a : B} {u : X} (l : a.val ≤ closedSub u)
    (h : compatible (piece p u) a) : a ≤ piece p u := by
  obtain ⟨c,r,t⟩ := (compatible_iff _ _).mp h
  exact (hull p f _ _).mpr l _ le_rfl c r t

include p f in
theorem closed_obstruction {a : B} {v : X}
    (r : ∀ b : B, compatible (piece p v) b → compatible a b) {u : X} (s : u ⊔ v = ⊤) :
    IsBoolean (a.val ⊓ closedSub u) ∧
      ∃ t : X, a.val ⊓ closedSub u = closedSub t := by
  let d : B := ⟨_,a.property.mono (inf_le_left (b := closedSub u))⟩
  obtain ⟨t,m⟩ := piece_onto p d
  have h : (piece p t).val = a.val ⊓ closedSub u := congrArg Subtype.val m
  have l : piece p t ≤ a := h.le.trans inf_le_left
  have z : closedSub t ≤ closedSub u :=
    closedSub_anti ((ClearOrder.zero (SigmaIdeal.principal t) _).mp (h.le.trans inf_le_right))
  refine ⟨d.property,t,h.symm.trans (le_antisymm
    ((ClearOrder.zero _ _).mpr le_rfl) ?_)⟩
  apply le_of_clear_le p
  intro w k
  exact le_of_compatible p f (a := piece p w) k
    (compatible_sub (r _ (separated p s _ (k.trans z))) l)

include p f n in
theorem inclusion (a b : B) : a ≤ b ↔ ∀ c : B, compatible b c → compatible a c := by
  refine ⟨fun l _ k => compatible_sub k l,?_⟩
  obtain ⟨v,rfl⟩ := piece_onto p b
  intro r
  refine le_of_compatible p f ?_ (r _ (compatible_refl _)).symm
  apply f
  intro u h
  obtain ⟨m,t,e⟩ := closed_obstruction p f r (closedSub_le_openSub_iff.mp h)
  rw [e] at m
  exact (openSub_isCompl_closedSub u).le_left_iff.mpr
    (disjoint_iff.mpr (e.trans ((closed_eq_bot_iff _).mpr (n t m))))

/-- The construction below can use a bare relation on a type.
There is no order structure assumed on its vertices. -/
def neighborhoods {T : Type*} (R : T → T → Prop) (a : T) := {b | R a b}

abbrev relationOrder {T : Type*} (R : T → T → Prop) :=
  (↥(Set.range (neighborhoods R)))ᵒᵈ

def fromCompatibility : B ≃o relationOrder (compatible (X := X)) := by
  let t (a : B) : relationOrder (compatible (X := X)) :=
    OrderDual.toDual ⟨_,Set.mem_range_self a⟩
  apply OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff t (fun a b => ?_))
  · intro y
    obtain ⟨a,h⟩ := (OrderDual.ofDual y).property
    exact ⟨a,Subtype.ext h⟩
  exact ⟨fun h => (inclusion p f n a b).mpr (fun _ m => h m),
    fun l _ k => (inclusion p f n a b).mp l _ k⟩

end SigmaSublocale.BooleanOrder
end
