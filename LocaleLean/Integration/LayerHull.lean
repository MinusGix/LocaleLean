/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ObservablePrices
import LocaleLean.SigmaSublocale.LayerRelations

/-! # Fitted hulls in paired logics

The first layer forces a specific part of the second. Fittedness,
price recovery and null recovery depend on this operation.
-/

namespace LayerRule
open SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] (F : LayerRule X Y)

/-- The part of the second layer forced by A in the first layer. -/
def forced (A : SigmaSublocale X) : SigmaSublocale Y :=
  InfSet.sInf {v | ∃ a b, A ≤ openSub a ∧ F.holds a b ∧ v = openSub b}

theorem forced_le {A : SigmaSublocale X} {a b} (le : A ≤ openSub a) (p : F.holds a b) :
    F.forced A ≤ openSub b := _root_.sInf_le ⟨a,b,le,p,rfl⟩

theorem le_forced {A : SigmaSublocale X} {B : SigmaSublocale Y}
    (h : ∀ a b, A ≤ openSub a → F.holds a b → B ≤ openSub b) : B ≤ F.forced A := by
  apply _root_.le_sInf
  rintro _ ⟨a,b,l,p,rfl⟩
  exact h a b l p

theorem forced_mono : Monotone F.forced :=
  fun _ _ le => F.le_forced fun _ _ l p => F.forced_le (le.trans l) p

@[simp] theorem forced_bot : F.forced ⊥ = ⊥ :=
  bot_unique ((F.forced_le bot_le (F.empty ⊥)).trans openSub_bot.le)

theorem le_open (A : SigmaSublocale X) (B : SigmaSublocale Y) (u : F.Opens) :
    F.regions (A,B) ≤ openSub u ↔ A ≤ openSub (left u) ∧ B ≤ openSub (right u) := by
  rw [← F.regions_open u,F.regions.le_iff_le]
  rfl

theorem lower (A : SigmaSublocale X) (B : SigmaSublocale Y) :
    F.regions (A,B ⊔ F.forced A) ≤ fittedHull (F.regions (A,B)) := by
  apply (le_fittedHull_iff _ _).mpr
  intro u h
  rw [F.le_open] at h ⊢
  exact ⟨h.1,sup_le h.2 (F.forced_le h.1 u.property)⟩

variable (fx : IsFitted X) (fy : IsFitted Y)
include fx fy

theorem hull (A : SigmaSublocale X) (B : SigmaSublocale Y) :
    fittedHull (F.regions (A,B)) = F.regions (A,B ⊔ F.forced A) := by
  refine le_antisymm ?_ (F.lower A B)
  obtain ⟨⟨C,D⟩,eq⟩ := F.regions.surjective (fittedHull (F.regions (A,B)))
  rw [← eq,F.regions.le_iff_le]
  have step (a b) (p : F.holds a b) (l : A ≤ openSub a) (r : B ≤ openSub b) :
      C ≤ openSub a ∧ D ≤ openSub b :=
    (F.le_open C D ⟨(a,b),p⟩).mp (eq.le.trans
      ((le_fittedHull_iff _ _).mp le_rfl _ ((F.le_open A B ⟨(a,b),p⟩).mpr ⟨l,r⟩)))
  refine ⟨fx A C fun a l => (step a ⊤ (F.full _) l (by rw [openSub_top]; exact le_top)).1,?_⟩
  change D ≤ B ⊔ F.forced A
  rw [forced,SigmaSublocale.sup_sInf]
  apply _root_.le_sInf
  rintro _ ⟨_,⟨a,b,l,p,rfl⟩,rfl⟩
  change D ≤ B ⊔ openSub b
  apply (closedSub_isCompl_openSub b).le_sup_right_iff_inf_left_le.mpr
  apply fy B
  intro v sub
  apply (closedSub_isCompl_openSub b).le_sup_right_iff_inf_left_le.mp
  rw [← openSub_sup]
  exact (step a _ (F.weaken p le_rfl le_sup_right) l
    (sub.trans (openSub_mono le_sup_left))).2

theorem fitted_iff : IsFitted F.Opens ↔ F.forced ⊤ = ⊥ := by
  constructor
  · intro fit
    have e := F.hull fx fy ⊤ ⊥
    have eq := isFitted_iff_eq_sInf.mp fit (F.regions (⊤,⊥))
    have k := congrArg Prod.snd (F.regions.injective (eq.trans e))
    exact bot_unique (le_sup_right.trans k.ge)
  intro zero A B le
  obtain ⟨⟨C,D⟩,rfl⟩ := F.regions.surjective A
  have z : F.forced C = ⊥ := bot_unique ((F.forced_mono le_top).trans zero.le)
  have incl := (le_fittedHull_iff B _).mpr le
  rwa [F.hull fx fy,z,sup_bot_eq] at incl

omit fx fy in
theorem through_forced (fit : IsFitted X) (R A : SigmaSublocale X) :
    (through R).forced A = R ⊓ A := by
  refine le_antisymm (le_inf (fit R _ fun v h => ?_) (fit A _ fun v h => ?_))
    ((through R).le_forced fun _ _ le p => (inf_le_inf_left _ le).trans p)
  · exact (through R).forced_le (a := ⊤) (by rw [openSub_top]; exact le_top)
      (inf_le_left.trans h)
  exact (through R).forced_le h inf_le_right

omit fx fy in
theorem through_fitted_iff (fit : IsFitted X) (R : SigmaSublocale X) :
    IsFitted (through R).Opens ↔ R = ⊥ := by
  rw [fitted_iff _ fit fit,through_forced fit,inf_top_eq]

omit fx fy in
theorem ordinal_forced {A : SigmaSublocale X} (ne : A ≠ ⊥) :
    (ordinalSum X Y).forced A = ⊤ := by
  apply top_unique
  apply le_forced
  rintro a b sub (rfl|rfl)
  · exact (ne (bot_unique (sub.trans openSub_bot.le))).elim
  exact openSub_top.ge

end LayerRule
