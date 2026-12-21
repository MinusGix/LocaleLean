/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ReferenceCalibration

/-! # Extending a local change of finite laws to all valuations

A change commuting with restriction to opens and bounded below by a
uniform positive factor extends by applying it on every finite patch.
Infinite prices stay infinite. The lower bound gives continuity when
the join of a sequence has infinite price.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open SigmaSublocale (openSub)

structure LocalChange (X : Type*) [SigmaFrame X] where
  act : FiniteLaw X → FiniteLaw X
  add : ∀ ν ρ, act (ν + ρ) = act ν + act ρ
  cut : ∀ ν x, act (ν.part (openSub x)) = (act ν).part (openSub x)
  lower : ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ ν x, ν x ≤ c * act ν x

namespace LocalChange
variable (T : LocalChange X) (p q : SigmaValuation X) {x y : X}

open Classical in
def value (x : X) :=
  if k : p x ≠ ∞ then T.act (p.patchLawAt ⟨x,k⟩) ⊤ else ∞

theorem finite (k : p x ≠ ∞) :
    T.value p x = T.act (p.patchLawAt ⟨x,k⟩) ⊤ := dite_eq_left k

theorem infinite (k : p x = ∞) : T.value p x = ∞ := dite_eq_right (not_ne_iff.mpr k)

theorem finite_iff : T.value p x ≠ ∞ ↔ p x ≠ ∞ :=
  ⟨fun h b => h (T.infinite p b),fun k => (T.finite p k).trans_ne ((T.act _).ne_top _)⟩

theorem local_value (k : p y ≠ ∞) (l : x ≤ y) :
    T.value p x = T.act (p.patchLawAt ⟨y,k⟩) x := by
  have h := ne_top_of_le_ne_top k (p.mono l)
  have e : p.patchLawAt ⟨x,h⟩ = (p.patchLawAt ⟨y,k⟩).part (openSub x) := by
    ext z
    rw [part_open,patchLawAt_apply,patchLawAt_apply,← inf_assoc,inf_eq_right.mpr l]
  rw [T.finite p h,e,T.cut,part_open,inf_top_eq]

theorem value_mono : Monotone (T.value p) := by
  intro x y l
  by_cases k : p y = ∞
  · rw [T.infinite p k]; exact le_top
  rw [T.local_value p k l,T.finite p k]
  exact (T.act _).mono le_top

theorem value_modular (x y : X) :
    T.value p x + T.value p y = T.value p (x ⊔ y) + T.value p (x ⊓ y) := by
  by_cases a : p x = ∞
  · simp [T.infinite p a,T.infinite p (top_unique (a.ge.trans
      (p.mono (le_sup_left : x ≤ x ⊔ y))))]
  by_cases b : p y = ∞
  · simp [T.infinite p b,T.infinite p (top_unique (b.ge.trans
      (p.mono (le_sup_right : y ≤ x ⊔ y))))]
  have k := sup_finite a b
  rw [T.local_value p k le_sup_left,T.local_value p k le_sup_right,
    T.local_value p k (le_refl _),T.local_value p k inf_le_sup]
  exact (T.act _).val.modular x y

theorem value_continuous {u : ℕ → X} (m : Monotone u) :
    T.value p (σSup u) = ⨆ n, T.value p (u n) := by
  by_cases z : p (σSup u) = ∞
  · rw [T.infinite p z]
    by_contra k
    obtain ⟨c,b,l⟩ := T.lower
    have s := ENNReal.mul_ne_top b (Ne.symm k)
    apply s
    apply top_unique
    refine z.ge.trans ?_
    rw [p.σcontinuous m]
    apply iSup_le
    intro n
    have f : p (u n) ≠ ∞ := (T.finite_iff p).mp
      (ne_top_of_le_ne_top (Ne.symm k) (le_iSup (fun i => T.value p (u i)) n))
    have g := l (p.patchLawAt ⟨u n,f⟩) ⊤
    rw [patchLawAt_apply,inf_top_eq,← T.finite p f] at g
    exact g.trans (mul_le_mul_right (le_iSup (fun i => T.value p (u i)) n) c)
  rw [T.local_value p z le_rfl,(T.act _).val.σcontinuous m]
  exact iSup_congr fun i => (T.local_value p z (le_σSup u i)).symm

def extend : SigmaValuation X where
  toFun := T.value p
  map_bot' := by
    rw [T.local_value p (show p ⊥ ≠ ∞ by simp) le_rfl]
    exact (T.act _).bot
  monotone' := T.value_mono p
  modular' := T.value_modular p
  σcontinuous' := fun _ => T.value_continuous p

theorem extend_apply (x) : T.extend p x = T.value p x := rfl

theorem extend_finite (ν : FiniteLaw X) : T.extend ν.val = (T.act ν).val := by
  have e : ν.val.patchLawAt ⟨⊤,ν.ne_top _⟩ = ν := by ext x; rw [patchLawAt_apply,top_inf_eq]
  exact SigmaValuation.ext fun x => by rw [extend_apply,T.local_value _ (ν.ne_top _) le_top,e]

theorem extend_add : T.extend (p.plus q) = (T.extend p).plus (T.extend q) := by
  apply SigmaValuation.ext
  intro x
  simp only [extend_apply,plus_apply]
  by_cases a : p x = ∞
  · simp [T.infinite p a,T.infinite (p.plus q) (x := x) (by simp [plus_apply,a])]
  by_cases b : q x = ∞
  · simp [T.infinite q b,T.infinite (p.plus q) (x := x) (by simp [plus_apply,b])]
  have c : p.plus q x ≠ ∞ := ENNReal.add_ne_top.mpr ⟨a,b⟩
  have e : (p.plus q).patchLawAt ⟨x,c⟩ = p.patchLawAt ⟨x,a⟩ + q.patchLawAt ⟨x,b⟩ := rfl
  rw [T.finite _ c,e,T.add,add_apply,T.finite _ a,T.finite _ b]

theorem extend_zero : T.extend p x = 0 ↔ p x = 0 := by
  constructor
  · intro e
    have k : p x ≠ ∞ := (T.finite_iff p).mp (e.trans_ne ENNReal.zero_ne_top)
    obtain ⟨c,_,l⟩ := T.lower
    have g := l (p.patchLawAt ⟨x,k⟩) ⊤
    rw [patchLawAt_apply,inf_top_eq,← T.finite p k,← extend_apply,e,mul_zero] at g
    exact bot_unique g
  intro e
  have k := e.trans_ne ENNReal.zero_ne_top
  have z : p.patchLawAt ⟨x,k⟩ = 0 := eq_zero_of_top (by rw [patchLawAt_apply,inf_top_eq,e])
  have t : T.act 0 = 0 := cancel (ρ := T.act 0) (by rw [← T.add,add_zero,zero_add])
  rw [extend_apply,T.finite p k,z,t,zero_apply]

theorem extend_patch (k : p x ≠ ∞) :
    (T.extend p).patchLawAt ⟨x,(T.finite_iff p).mpr k⟩ = T.act (p.patchLawAt ⟨x,k⟩) := by
  have e := T.cut (p.patchLawAt ⟨x,k⟩) x
  rw [part_eq_iff.mpr (patch_support _)] at e
  ext y
  rw [patchLawAt_apply,extend_apply,T.local_value p k inf_le_left]
  exact (part_open _ _ _).symm.trans (congrArg (fun u : FiniteLaw X => u y) e.symm)

theorem extend_leftInverse {S : LocalChange X} (i : Function.LeftInverse S.act T.act) :
    S.extend (T.extend p) = p := by
  apply SigmaValuation.ext
  intro x
  by_cases k : p x = ∞
  · rw [extend_apply,S.infinite _ (T.infinite p k),k]
  have b : T.extend p x ≠ ∞ := (T.finite_iff p).mpr k
  rw [extend_apply,S.finite _ b,T.extend_patch p k,i _,patchLawAt_apply,inf_top_eq]

end LocalChange
end SigmaValuation.FiniteLaw
end
