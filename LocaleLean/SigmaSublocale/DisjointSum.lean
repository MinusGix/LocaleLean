/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Fitted

/-! # Binary disjoint sums of σ-locales

The opens are pairs. Every σ-congruence splits into its two
restrictions. The resulting isomorphism preserves observable families.
-/

/-- The opens of the disjoint sum. A type synonym keeps the pointwise
σ-frame instance separate from complete-lattice instances on products. -/
def SumOpens (X Y : Type*) := X × Y

namespace SumOpens
open SigmaSublocale SigmaCompleteLattice
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]

instance : SigmaFrame (SumOpens X Y) where
  toLattice := inferInstanceAs (Lattice (X × Y))
  toBoundedOrder := inferInstanceAs (BoundedOrder (X × Y))
  σSup f := (σSup fun n => (f n).1,σSup fun n => (f n).2)
  le_σSup f n := ⟨le_σSup (fun i => (f i).1) n,le_σSup (fun i => (f i).2) n⟩
  σSup_le f p h := ⟨σSup_le (fun i => (f i).1) p.1 fun n => (h n).1,
    σSup_le (fun i => (f i).2) p.2 fun n => (h n).2⟩
  inf_σSup_le p f := ⟨SigmaFrame.inf_σSup_le p.1 (fun i => (f i).1),
    SigmaFrame.inf_σSup_le p.2 (fun i => (f i).2)⟩

/-- The two components of a disjoint sum of regions. -/
def pair (a : SigmaSublocale X) (b : SigmaSublocale Y) : SigmaSublocale (SumOpens X Y) where
  rel x y := a.rel x.1 y.1 ∧ b.rel x.2 y.2
  equiv := ⟨fun _ => ⟨a.refl _,b.refl _⟩, fun h => ⟨a.symm h.1,b.symm h.2⟩,
    fun h k => ⟨a.trans h.1 k.1,b.trans h.2 k.2⟩⟩
  inf_congr h k := ⟨a.inf_congr h.1 k.1,b.inf_congr h.2 k.2⟩
  σSup_congr h := ⟨a.σSup_congr (fun i => (h i).1),b.σSup_congr (fun i => (h i).2)⟩

def left (Z : SigmaSublocale (SumOpens X Y)) : SigmaSublocale X where
  rel u v := Z.rel (u,⊥) (v,⊥)
  equiv := ⟨fun _ => Z.refl _, fun h => Z.symm h,fun h k => Z.trans h k⟩
  inf_congr {a b c d} h k := by
    have t := Z.inf_congr h k
    change Z.rel (a ⊓ c,(⊥ : Y) ⊓ ⊥) (b ⊓ d,⊥ ⊓ ⊥) at t
    rwa [inf_idem] at t
  σSup_congr {f g} h := by
    have t := Z.σSup_congr (f := fun i => (f i,⊥)) (g := fun i => (g i,⊥)) h
    change Z.rel (σSup f,σSup fun _ => (⊥ : Y)) (σSup g,σSup fun _ => ⊥) at t
    rwa [σSup_const] at t

def right (Z : SigmaSublocale (SumOpens X Y)) : SigmaSublocale Y where
  rel u v := Z.rel (⊥,u) (⊥,v)
  equiv := ⟨fun _ => Z.refl _, fun h => Z.symm h,fun h k => Z.trans h k⟩
  inf_congr {a b c d} h k := by
    have t := Z.inf_congr h k
    change Z.rel ((⊥ : X) ⊓ ⊥,a ⊓ c) (⊥ ⊓ ⊥,b ⊓ d) at t
    rwa [inf_idem] at t
  σSup_congr {f g} h := by
    have t := Z.σSup_congr (f := fun i => (⊥,f i)) (g := fun i => (⊥,g i)) h
    change Z.rel (σSup (fun _ => (⊥ : X)),σSup f) (σSup (fun _ => ⊥),σSup g) at t
    rwa [σSup_const] at t

theorem pair_components (Z : SigmaSublocale (SumOpens X Y)) : pair (left Z) (right Z) = Z := by
  apply SigmaSublocale.ext
  rintro ⟨a,b⟩ ⟨c,d⟩
  constructor
  · rintro ⟨h,k⟩
    have t := Z.sup_congr (show Z.rel (a,⊥) (c,⊥) from h) (show Z.rel (⊥,b) (⊥,d) from k)
    change Z.rel (a ⊔ ⊥,⊥ ⊔ b) (c ⊔ ⊥,⊥ ⊔ d) at t
    rwa [sup_bot_eq,bot_sup_eq,sup_bot_eq,bot_sup_eq] at t
  intro h
  constructor
  · have t := Z.inf_congr h (Z.refl (⊤,⊥))
    change Z.rel (a ⊓ ⊤,b ⊓ ⊥) (c ⊓ ⊤,d ⊓ ⊥) at t
    rwa [inf_top_eq,inf_bot_eq,inf_top_eq,inf_bot_eq] at t
  have t := Z.inf_congr h (Z.refl (⊥,⊤))
  change Z.rel (a ⊓ ⊥,b ⊓ ⊤) (c ⊓ ⊥,d ⊓ ⊤) at t
  rwa [inf_bot_eq,inf_top_eq,inf_bot_eq,inf_top_eq] at t

theorem pair_le_pair {a c : SigmaSublocale X} {b d : SigmaSublocale Y} :
    pair a b ≤ pair c d ↔ a ≤ c ∧ b ≤ d :=
  ⟨fun h => ⟨fun x y r => (h (x,⊥) (y,⊥) ⟨r,d.refl _⟩).1,
    fun x y r => (h (⊥,x) (⊥,y) ⟨c.refl _,r⟩).2⟩,
    fun h _ _ r => ⟨h.1 _ _ r.1,h.2 _ _ r.2⟩⟩

def regions : SigmaSublocale X × SigmaSublocale Y ≃o SigmaSublocale (SumOpens X Y) where
  toFun p := pair p.1 p.2
  invFun Z := (left Z,right Z)
  left_inv p := by
    apply Prod.ext <;> apply SigmaSublocale.ext <;> intro a b
    · exact ⟨fun h => h.1,fun h => ⟨h,p.2.refl _⟩⟩
    exact ⟨fun h => h.2,fun h => ⟨p.1.refl _,h⟩⟩
  right_inv := pair_components
  map_rel_iff' := pair_le_pair

theorem pair_open (a : X) (b : Y) :
    pair (openSub a) (openSub b) = openSub (α := SumOpens X Y) (a,b) := by
  apply SigmaSublocale.ext
  intro x y
  change (_ ∧ _) ↔ ((x.1 ⊓ a,x.2 ⊓ b) = (y.1 ⊓ a,y.2 ⊓ b))
  exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

theorem fitted (fx : IsFitted X) (fy : IsFitted Y) : IsFitted (SumOpens X Y) := by
  intro A B h
  rw [← pair_components A,← pair_components B] at h ⊢
  apply pair_le_pair.mpr
  constructor
  · apply fx
    intro x le
    have t := h (x,⊤)
    rw [← pair_open,pair_le_pair,pair_le_pair,openSub_top] at t
    exact (t ⟨le,le_top⟩).1
  apply fy
  intro y le
  have t := h (⊤,y)
  rw [← pair_open,pair_le_pair,pair_le_pair,openSub_top] at t
  exact (t ⟨le_top,le⟩).2

end SumOpens
