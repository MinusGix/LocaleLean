/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaFrameHom
import LocaleLean.SigmaSublocale

/-! # Observable pairs on two layers

Allow a prescribed collection of pairs of opens. Include every pair
with empty first or full second coordinate. All such logics have the
same region lattice, the product of the two given region lattices.
-/

namespace SigmaSublocale
variable {Y : Type*} [SigmaFrame Y]

/-- Cancellation in the distributive lattice modulo a σ-congruence. -/
theorem rel_of_inf_sup (Z : SigmaSublocale Y) {a b s : Y}
    (i : Z.rel (a ⊓ s) (b ⊓ s)) (u : Z.rel (a ⊔ s) (b ⊔ s)) : Z.rel a b := by
  have step {x y : Y} (h : Z.rel (x ⊓ s) (y ⊓ s)) (k : Z.rel (x ⊔ s) (y ⊔ s)) :
      Z.rel x (x ⊓ y) := by
    have e := Z.inf_congr (Z.refl x) k
    rw [inf_sup_self,inf_sup_left] at e
    have t : Z.rel (x ⊓ s) (x ⊓ y ⊓ s) := by
      simpa only [← inf_assoc,inf_idem] using Z.inf_congr (Z.refl x) h
    exact Z.trans e (by simpa only [sup_inf_self] using Z.sup_congr (Z.refl (x ⊓ y)) t)
  exact Z.trans (step i u) (Z.symm (by rw [inf_comm a b]; exact step (Z.symm i) (Z.symm u)))

end SigmaSublocale

open SigmaCompleteLattice

/-- A sub-σ-frame of pairs containing the two boundary families. -/
structure LayerRule (X : Type*) (Y : Type*) [SigmaFrame X] [SigmaFrame Y] where
  holds : X → Y → Prop
  full : ∀ a, holds a ⊤
  empty : ∀ b, holds ⊥ b
  meet : ∀ {a b c d}, holds a b → holds c d → holds (a ⊓ c) (b ⊓ d)
  join : ∀ {a b c d}, holds a b → holds c d → holds (a ⊔ c) (b ⊔ d)
  countable : ∀ {f : ℕ → X} {g : ℕ → Y}, (∀ i, holds (f i) (g i)) → holds (σSup f) (σSup g)

namespace LayerRule
open SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]

def Opens (F : LayerRule X Y) := {p : X × Y // F.holds p.1 p.2}
variable {F : LayerRule X Y}

instance : PartialOrder F.Opens := inferInstanceAs (PartialOrder (Subtype _))

def left (a : F.Opens) := a.val.1
def right (a : F.Opens) := a.val.2

@[ext] theorem Opens.ext {a b : F.Opens} (h : left a = left b) (k : right a = right b) :
    a = b := Subtype.ext (Prod.ext h k)

instance : SigmaFrame F.Opens where
  top := ⟨(⊤,⊤),F.full _⟩
  bot := ⟨(⊥,⊥),F.empty _⟩
  inf a b := ⟨(left a ⊓ left b,right a ⊓ right b),F.meet a.property b.property⟩
  sup a b := ⟨(left a ⊔ left b,right a ⊔ right b),F.join a.property b.property⟩
  inf_le_left _ _ := ⟨inf_le_left,inf_le_left⟩
  inf_le_right _ _ := ⟨inf_le_right,inf_le_right⟩
  le_inf _ _ _ h k := ⟨le_inf h.1 k.1,le_inf h.2 k.2⟩
  le_sup_left _ _ := ⟨le_sup_left,le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right,le_sup_right⟩
  sup_le _ _ _ h k := ⟨sup_le h.1 k.1,sup_le h.2 k.2⟩
  le_top _ := ⟨le_top,le_top⟩
  bot_le _ := ⟨bot_le,bot_le⟩
  σSup f := ⟨(σSup (left ∘ f),σSup (right ∘ f)),F.countable fun i => (f i).property⟩
  le_σSup f i := ⟨le_σSup (left ∘ f) i,le_σSup (right ∘ f) i⟩
  σSup_le _ _ h := ⟨σSup_le _ _ fun i => (h i).1,σSup_le _ _ fun i => (h i).2⟩
  inf_σSup_le a f := ⟨SigmaFrame.inf_σSup_le (left a) (left ∘ f),
    SigmaFrame.inf_σSup_le (right a) (right ∘ f)⟩

variable (F)

def above (x : X) : F.Opens := ⟨(x,⊤),F.full _⟩
def below (r : Y) : F.Opens := ⟨(⊥,r),F.empty _⟩

theorem meet_right (a : F.Opens) : a ⊓ below F ⊤ = below F (right a) :=
  Opens.ext (inf_bot_eq (left a)) (inf_top_eq (right a))

theorem join_right (a : F.Opens) : a ⊔ below F ⊤ = above F (left a) :=
  Opens.ext (sup_bot_eq (left a)) (sup_top_eq (right a))

def pair (A : SigmaSublocale X) (B : SigmaSublocale Y) :
    SigmaSublocale F.Opens where
  rel a b := A.rel (left a) (left b) ∧ B.rel (right a) (right b)
  equiv := ⟨fun _ => ⟨A.refl _,B.refl _⟩,fun h => ⟨A.symm h.1,B.symm h.2⟩,
    fun h k => ⟨A.trans h.1 k.1,B.trans h.2 k.2⟩⟩
  inf_congr h k := ⟨A.inf_congr h.1 k.1,B.inf_congr h.2 k.2⟩
  σSup_congr h := ⟨A.σSup_congr (fun i => (h i).1),B.σSup_congr (fun i => (h i).2)⟩

def atLeft (Z : SigmaSublocale F.Opens) : SigmaSublocale X where
  rel a b := Z.rel (above F a) (above F b)
  equiv := ⟨fun _ => Z.refl _,fun h => Z.symm h,fun h k => Z.trans h k⟩
  inf_congr {a b c d} h k := by
    have e (x y : X) : above F x ⊓ above F y = above F (x ⊓ y) :=
      Opens.ext rfl (inf_idem (⊤ : Y))
    simpa only [e] using Z.inf_congr h k
  σSup_congr {f g} h := by
    have e (s : ℕ → X) : σSup (above F ∘ s) = above F (σSup s) :=
      Opens.ext rfl (σSup_const (⊤ : Y))
    simpa only [e] using Z.σSup_congr (f := above F ∘ f) (g := above F ∘ g) h

def atRight (Z : SigmaSublocale F.Opens) : SigmaSublocale Y where
  rel a b := Z.rel (below F a) (below F b)
  equiv := ⟨fun _ => Z.refl _,fun h => Z.symm h,fun h k => Z.trans h k⟩
  inf_congr {a b c d} h k := by
    have e (x y : Y) : below F x ⊓ below F y = below F (x ⊓ y) :=
      Opens.ext (inf_idem (⊥ : X)) rfl
    simpa only [e] using Z.inf_congr h k
  σSup_congr {f g} h := by
    have e (s : ℕ → Y) : σSup (below F ∘ s) = below F (σSup s) :=
      Opens.ext (σSup_const (⊥ : X)) rfl
    simpa only [e] using Z.σSup_congr (f := below F ∘ f) (g := below F ∘ g) h

theorem pair_components (Z : SigmaSublocale F.Opens) :
    pair F (atLeft F Z) (atRight F Z) = Z := by
  apply SigmaSublocale.ext
  intro a b
  change Z.rel (above F (left a)) (above F (left b)) ∧
    Z.rel (below F (right a)) (below F (right b)) ↔ _
  rw [← join_right,← join_right,← meet_right,← meet_right]
  exact ⟨fun h => Z.rel_of_inf_sup h.2 h.1,
    fun h => ⟨Z.sup_congr h (Z.refl _),Z.inf_congr h (Z.refl _)⟩⟩

def regions : SigmaSublocale X × SigmaSublocale Y ≃o
    SigmaSublocale F.Opens where
  toFun p := pair F p.1 p.2
  invFun Z := (atLeft F Z,atRight F Z)
  left_inv p := by
    apply Prod.ext <;> apply SigmaSublocale.ext <;> intro a b
    · exact ⟨fun h => h.1,fun h => ⟨h,p.2.refl _⟩⟩
    exact ⟨fun h => h.2,fun h => ⟨p.1.refl _,h⟩⟩
  right_inv := pair_components F
  map_rel_iff' := by
    intro p q
    exact ⟨fun h => ⟨fun x y r => (h (above F x) (above F y) ⟨r,q.2.refl _⟩).1,
      fun x y r => (h (below F x) (below F y) ⟨q.1.refl _,r⟩).2⟩,
      fun h _ _ r => ⟨h.1 _ _ r.1,h.2 _ _ r.2⟩⟩

theorem regions_open (a : F.Opens) :
    regions F (openSub (left a),openSub (right a)) = openSub a := by
  apply SigmaSublocale.ext
  intro x y
  change (left (x ⊓ a) = left (y ⊓ a) ∧ right (x ⊓ a) = right (y ⊓ a)) ↔ (x ⊓ a = y ⊓ a)
  exact ⟨fun h => Opens.ext h.1 h.2,fun h => ⟨congrArg left h,congrArg right h⟩⟩

end LayerRule
