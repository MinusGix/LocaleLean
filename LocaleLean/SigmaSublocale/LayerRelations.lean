/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.LayerRule
import LocaleLean.SigmaSublocale.KernelPresentation

/-! # Pairing two layers of the same logic

The reflexive transitive rules are classified by sublocales. Each such
rule allows exactly the implications which hold on its parameter.
-/

namespace LayerRule
open SigmaSublocale SigmaCompleteLattice
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]

theorem weaken (F : LayerRule X Y) {a b c d} (h : F.holds a b) (l : c ≤ a) (r : b ≤ d) :
    F.holds c d := by
  simpa only [inf_eq_right.mpr l,inf_top_eq,sup_bot_eq,sup_eq_right.mpr r] using
    F.join (F.meet h (F.full c)) (F.empty d)

def through (R : SigmaSublocale X) : LayerRule X X where
  holds a b := R ⊓ openSub a ≤ openSub b
  full a := by rw [openSub_top]; exact le_top
  empty b := by rw [openSub_bot,inf_bot_eq]; exact bot_le
  meet {a b c d} h k := by
    rw [openSub_inf,openSub_inf,← inf_assoc]
    exact le_inf (inf_le_left.trans h) ((inf_le_inf_right _ inf_le_left).trans k)
  join {a b c d} h k := by
    rw [openSub_sup,openSub_sup,inf_sup_left]
    exact sup_le_sup h k
  countable {f g} h := by
    rw [inf_openSub_σSup,openSub_σSup]
    exact SigmaSublocale.iSup_le _ _ fun i =>
      (h i).trans (SigmaSublocale.le_iSup (fun j => openSub (g j)) i)

theorem through_rel (R : SigmaSublocale X) (a b : X) :
    R.rel a b ↔ (through R).holds a b ∧ (through R).holds b a := by
  rw [rel_iff_restrictions]
  exact ⟨fun e => ⟨e.le.trans inf_le_right,e.ge.trans inf_le_right⟩,fun h =>
    le_antisymm (le_inf inf_le_left h.1) (le_inf inf_le_left h.2)⟩

theorem through_order (R S : SigmaSublocale X) :
    (∀ a b, (through R).holds a b → (through S).holds a b) ↔ S ≤ R :=
  ⟨fun k x y e => (through_rel S x y).mpr
    ⟨k x y ((through_rel _ _ _).mp e).1,k y x ((through_rel _ _ _).mp e).2⟩,
    fun le _ _ h => (inf_le_inf_right _ le).trans h⟩

theorem through_injective : Function.Injective (@through X _) := by
  intro R S e
  exact le_antisymm ((through_order _ _).mp (by rw [e]; exact fun _ _ h => h))
    ((through_order _ _).mp (by rw [e]; exact fun _ _ h => h))

theorem through_preorder (R : SigmaSublocale X) :
    (∀ a, (through R).holds a a) ∧
      ∀ a b c, (through R).holds a b → (through R).holds b c → (through R).holds a c :=
  ⟨fun _ => inf_le_right,fun _ _ _ h k => (le_inf inf_le_left h).trans k⟩

/-- Reflexive transitive patterns are precisely sublocale implications. -/
theorem preorder_iff (F : LayerRule X X) :
    ((∀ a, F.holds a a) ∧ ∀ a b c, F.holds a b → F.holds b c → F.holds a c) ↔
      ∃! R : SigmaSublocale X, F = through R := by
  constructor
  · rintro ⟨refl,tr⟩
    let R : SigmaSublocale X := {
      rel := fun a b => F.holds a b ∧ F.holds b a
      equiv := ⟨fun _ => ⟨refl _,refl _⟩,fun h => h.symm,
        fun h k => ⟨tr _ _ _ h.1 k.1,tr _ _ _ k.2 h.2⟩⟩
      inf_congr := fun h k => ⟨F.meet h.1 k.1,F.meet h.2 k.2⟩
      σSup_congr := fun h => ⟨F.countable fun i => (h i).1,F.countable fun i => (h i).2⟩ }
    have same (a b) : F.holds a b ↔ (through R).holds a b := by
      have eq : (through R).holds a b ↔ R.rel a (a ⊓ b) := by
        rw [rel_iff_restrictions,openSub_inf,← inf_assoc,eq_comm,inf_eq_left]
        rfl
      rw [eq]
      exact ⟨fun h => ⟨by simpa only [inf_idem] using F.meet (refl a) h,
        F.weaken (refl a) inf_le_left le_rfl⟩,
        fun h => F.weaken h.1 le_rfl inf_le_right⟩
    have ext {P Q : LayerRule X X} (e : P.holds = Q.holds) : P = Q := by
      cases P; cases Q; cases e; rfl
    have e := ext (show F.holds = (through R).holds from
      funext fun a => funext fun b => propext (same a b))
    exact ⟨R,e,fun S h => through_injective (h.symm.trans e)⟩
  rintro ⟨R,rfl,_⟩
  exact through_preorder R

/-- Every nonempty first test requires the entire second layer. -/
def ordinalSum (X : Type*) (Y : Type*) [SigmaFrame X] [SigmaFrame Y] : LayerRule X Y where
  holds a b := a = ⊥ ∨ b = ⊤
  full _ := Or.inr rfl
  empty _ := Or.inl rfl
  meet := by rintro _ _ _ _ (rfl|rfl) (rfl|rfl) <;> simp
  join := by rintro _ _ _ _ (rfl|rfl) (rfl|rfl) <;> simp
  countable {f g} p := by
    by_cases h : ∀ i, f i = ⊥
    · exact Or.inl (bot_unique (σSup_le _ _ fun i => (h i).le))
    obtain ⟨i,ne⟩ := not_forall.mp h
    exact Or.inr (top_unique (((p i).resolve_left ne).ge.trans (le_σSup _ i)))

end LayerRule
