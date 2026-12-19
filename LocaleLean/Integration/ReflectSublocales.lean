/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.PullbackSublocale
import LocaleLean.SigmaFrame.Quotient

/-! # Reflecting all sublocales after a single decision

Suppose every new report agrees with an old one on each of the two
sides of one old open. If the map on opens is injective, the map on
sublocales reflects order. No probability assumptions enter this lemma.
-/

namespace SigmaSublocale
open SigmaCompleteLattice
variable {X Y T : Type*} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame T]
  {b : X →σ Y} {c : Y →σ T}

/-- A pullback introduces no extra identifications between old reports
on any sublocale. -/
def ReflectsSublocales (b : X →σ Y) : Prop :=
  ∀ Z : SigmaSublocale X, ∀ U V, (pullback b Z).rel (b U) (b V) → Z.rel U V

namespace ReflectsSublocales

theorem le_iff (h : ReflectsSublocales b) (A B : SigmaSublocale X) :
    pullback b A ≤ pullback b B ↔ A ≤ B :=
  ⟨fun le U V e => h A U V (le _ _ (pullback_of_rel b e)), pullback_mono b⟩

theorem empty_iff (h : ReflectsSublocales b) (Z : SigmaSublocale X) :
    pullback b Z = ⊥ ↔ Z = ⊥ := by
  simpa only [pullback_bot, le_bot_iff] using h.le_iff Z ⊥

theorem comp (hc : ReflectsSublocales c) (hb : ReflectsSublocales b) :
    ReflectsSublocales (c.comp b) := by
  intro Z U V e
  have sub : pullback c (pullback b Z) ≤ pullback (c.comp b) Z :=
    le_pullback_of_forall _ _ _ fun _ _ a => pullback_of_rel _ (pullback_of_rel _ a)
  exact hb Z U V (hc _ _ _ (sub _ _ e))

theorem project (hb : Function.Injective b) (Z : SigmaSublocale X)
    (d : X → X) (p : Y → Y)
    (agree : ∀ U, b (d U) = p (b U))
    (lift : ∀ A, ∃ U, b U = p A)
    (rel : ∀ U V, Z.rel U V → Z.rel (d U) (d V))
    (meet : ∀ A B, p (A ⊓ B) = p A ⊓ p B)
    (join : ∀ W, p (σSup W) = σSup (fun i => p (W i)))
    {U V : X} (e : (pullback b Z).rel (b U) (b V)) : Z.rel (d U) (d V) := by
  choose f hf using lift
  have a (U) : f (b U) = d U := hb ((hf _).trans (agree U).symm)
  have m (A B) : f (A ⊓ B) = f A ⊓ f B := by
    apply hb
    rw [b.map_inf, hf, hf, hf, meet]
  have j (W) : f (σSup W) = σSup (fun i => f (W i)) := by
    apply hb
    rw [hf, b.map_σSup, join]
    exact congrArg σSup (funext fun i => (hf _).symm)
  suffices step : ∀ A B, PullbackRel b Z A B → Z.rel (f A) (f B) by
    rw [← a U, ← a V]
    exact step _ _ e
  intro A B h
  induction h with
  | base he => rw [a, a]; exact rel _ _ he
  | refl => exact Z.refl _
  | symm _ ih => exact Z.symm ih
  | trans _ _ i k => exact Z.trans i k
  | inf_congr _ _ i k => rw [m, m]; exact Z.inf_congr i k
  | σSup_congr _ ih => rw [j, j]; exact Z.σSup_congr ih

theorem of_split (hb : Function.Injective b) (W : X)
    (left : ∀ A, ∃ U, b U = A ⊓ b W) (right : ∀ A, ∃ U, b U = A ⊔ b W) :
    ReflectsSublocales b := by
  intro Z U V e
  have a : Z.rel (U ⊓ W) (V ⊓ W) :=
    project hb Z (· ⊓ W) (· ⊓ b W) (fun A => b.map_inf A W) left
      (fun _ _ h => Z.inf_congr h (Z.refl _))
      (fun _ _ => by rw [inf_inf_inf_comm _ (b W), inf_idem])
      (fun _ => SigmaFrame.σSup_inf_eq _ _) e
  have d : Z.rel (U ⊔ W) (V ⊔ W) :=
    project hb Z (· ⊔ W) (· ⊔ b W) (fun A => b.map_sup A W) right
      (fun _ _ h => Z.sup_congr h (Z.refl _)) (fun _ _ => sup_inf_right _ _ _)
      (fun _ => σSup_sup_eq _ _) e
  let q := SigmaSublocale.Quotient.mkHom Z
  apply SigmaSublocale.Quotient.mk_eq_mk.mp
  apply eq_of_inf_eq_sup_eq (W := q W)
  · change q U ⊓ q W = q V ⊓ q W
    rw [← q.map_inf, ← q.map_inf]
    exact SigmaSublocale.Quotient.mk_eq_mk.mpr a
  · change q U ⊔ q W = q V ⊔ q W
    rw [← q.map_sup, ← q.map_sup]
    exact SigmaSublocale.Quotient.mk_eq_mk.mpr d

theorem of_bijective (h : Function.Bijective b) : ReflectsSublocales b :=
  of_split h.1 ⊤ (fun _ => h.2 _) (fun _ => h.2 _)

end ReflectsSublocales
end SigmaSublocale
