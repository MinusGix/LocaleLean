/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DirectedUnion
import LocaleLean.PullbackSublocale

/-! # Gluing σ-congruences over countably directed unions

Persistence only says that equations remain true in all later
stages. The resulting congruence on the union asserts exactly the
equations true at some stage.
-/

open SigmaSublocale
open SigmaCompleteLattice
noncomputable section
namespace SigmaFrame
variable {ι : Type*} [Preorder ι] {X : ι → Type*} [∀ i, SigmaFrame (X i)]
  {Y Z : Type*} [SigmaFrame Y] [SigmaFrame Z]
namespace DirectedUnion
variable (U : DirectedUnion X Y) {i j k : ι}

variable {B : ∀ i, SigmaSublocale (X i)}

/-- An equation valid at a stage is still valid at every refinement. -/
def Persistent (B : ∀ i, SigmaSublocale (X i)) :=
  ∀ ⦃i j⦄ (h : i ≤ j), B j ≤ pullback (U.step h) (B i)

def Related (B : ∀ i, SigmaSublocale (X i)) (a b : Y) : Prop :=
  ∃ i, ∃ x y : X i, U.inc i x = a ∧ U.inc i y = b ∧ (B i).rel x y

variable {U}

theorem Persistent.later (p : U.Persistent B) {x y : X i} (r : (B i).rel x y)
    (h : i ≤ j) : (B j).rel (U.step h x) (U.step h y) :=
  p h _ _ (pullback_of_rel _ r)

theorem Persistent.at_stage (p : U.Persistent B) (x y : X i) :
    U.Related B (U.inc i x) (U.inc i y) ↔
      ∃ j, ∃ h : i ≤ j, (B j).rel (U.step h x) (U.step h y) := by
  constructor
  · rintro ⟨j,u,v,e,g,r⟩
    obtain ⟨k,h,l⟩ := U.common i j
    have a : U.step l u = U.step h x := U.inj k (by rw [U.comm,U.comm,e])
    have b : U.step l v = U.step h y := U.inj k (by rw [U.comm,U.comm,g])
    exact ⟨k,h,by rw [← a,← b]; exact p.later r l⟩
  rintro ⟨j,h,r⟩
  exact ⟨j,_,_,U.comm h x,U.comm h y,r⟩

/-- A countable list of equations has one stage of verification. -/
theorem Persistent.list (p : U.Persistent B) {f g : ℕ → Y}
    (r : ∀ n, U.Related B (f n) (g n)) :
    ∃ i, ∃ x y : ℕ → X i, ∀ n,
      U.inc i (x n) = f n ∧ U.inc i (y n) = g n ∧ (B i).rel (x n) (y n) := by
  unfold Related at r
  choose a u v e l k using r
  obtain ⟨i,t⟩ := U.upper a
  exact ⟨i,fun n => U.step (t n) (u n),fun n => U.step (t n) (v n),
    fun n => ⟨(U.comm _ _).trans (e n),(U.comm _ _).trans (l n),p.later (k n) _⟩⟩

/-- Gluing needs no completion of the union of the relations. -/
def Persistent.region (p : U.Persistent B) : SigmaSublocale Y where
  rel := U.Related B
  equiv := {
    refl := by
      intro a
      obtain ⟨i,x,rfl⟩ := U.one a
      exact ⟨i,x,x,rfl,rfl,(B i).refl x⟩
    symm := by
      rintro _ _ ⟨i,x,y,rfl,rfl,e⟩
      exact ⟨i,y,x,rfl,rfl,(B i).symm e⟩
    trans := by
      rintro a b c ⟨i,x,y,rfl,rfl,e⟩ ⟨j,u,v,r,rfl,t⟩
      obtain ⟨k,h,l⟩ := U.common i j
      have s : U.step l u = U.step h y := U.inj k (by rw [U.comm,U.comm,r])
      exact ⟨k,_,_,U.comm h x,U.comm l v,(B k).trans (p.later e h)
        (by rw [← s]; exact p.later t l)⟩ }
  inf_congr := by
    rintro _ _ _ _ ⟨i,x,y,rfl,rfl,e⟩ ⟨j,u,v,rfl,rfl,t⟩
    obtain ⟨k,h,l⟩ := U.common i j
    exact ⟨k,_,_,by rw [(U.inc k).map_inf,U.comm,U.comm],
      by rw [(U.inc k).map_inf,U.comm,U.comm],(B k).inf_congr (p.later e h) (p.later t l)⟩
  σSup_congr := by
    intro f g r
    obtain ⟨i,x,y,k⟩ := p.list r
    exact ⟨i,σSup x,σSup y,((U.inc i).map_σSup x).trans (congrArg σSup
      (funext fun n => (k n).1)),((U.inc i).map_σSup y).trans
      (congrArg σSup (funext fun n => (k n).2.1)),(B i).σSup_congr fun n => (k n).2.2⟩

theorem Persistent.le (p : U.Persistent B) (i : ι) :
    p.region ≤ pullback (U.inc i) (B i) :=
  le_pullback_of_forall _ _ _ fun x y k => ⟨i,x,y,rfl,rfl,k⟩

theorem Persistent.le_iff (p : U.Persistent B) (A : SigmaSublocale Y) :
    A ≤ p.region ↔ ∀ i, A ≤ pullback (U.inc i) (B i) := by
  refine ⟨fun e i => e.trans (p.le i),?_⟩
  rintro h _ _ ⟨i,x,y,rfl,rfl,k⟩
  exact h i _ _ (pullback_of_rel _ k)

end DirectedUnion
end SigmaFrame
end
