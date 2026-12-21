/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.WideCube
import LocaleLean.Integration.ExtensionOrder

/-! # A Dirac law with nonunique σ-valuation extensions

The original logic is Boolean and hence fitted. The extensions can
give the atomic sublocale at the origin either mass zero or mass one.
Their pointwise order is inclusion modulo small sets of coordinates.
-/

namespace LocaleLean.Integration.WideCube
open SigmaSublocale SigmaCompleteLattice SigmaValuation
open scoped ENNReal
noncomputable section

open Classical in
def extension (D : Set Index) : SigmaValuation Region where
  toFun Z := if Accepts D Z then 1 else 0
  map_bot' := by simp [rejects_bot]
  monotone' := by
    intro A B l
    by_cases a : Accepts D A
    · simp [a,accepts_mono a l]
    simp [a]
  modular' A B := by
    rw [accepts_sup,accepts_inf]
    by_cases a : Accepts D A <;> by_cases b : Accepts D B <;> simp [a,b]
  σcontinuous' f _ := by
    rw [accepts_σSup]
    split
    next h =>
      obtain ⟨i,hi⟩ := h
      exact le_antisymm (_root_.le_iSup_of_le i (by simp [hi]))
        (_root_.iSup_le fun j => by split <;> simp)
    next h => simp [not_exists.mp h]

open Classical in
theorem extension_apply (D : Set Index) (Z : Region) :
    extension D Z = if Accepts D Z then 1 else 0 := rfl

instance (D : Set Index) : IsProbabilityValuation (extension D) :=
  ⟨by simp [extension_apply,accepts_top]⟩

theorem agrees (D : Set Index) :
    (extension D).onOpens = dirac (point origin) := by
  classical
  apply SigmaValuation.ext
  intro a
  change extension D (openSub a) = _
  rw [extension_apply,dirac_apply]
  exact if_congr (accepts_open D a) rfl rfl

def zeroAt (i : Index) : Events :=
  ⟨{x | x i = false},{i},Set.countable_singleton _,fun _ _ e =>
    iff_of_eq (congrArg (· = false) (e (Set.mem_singleton i)))⟩

/-- A possibly uncountable meet of clopens. -/
def fibre (E : Set Index) : Region := ⨅ i ∈ E, openSub (zeroAt i)

theorem point_fibre (x : Cube) (E : Set Index) :
    kernel (point x) ≤ fibre E ↔ Set.EqOn x origin E := by
  simp only [fibre,le_iInf_iff,Point.kernel_le_open_iff]
  exact ⟨fun h i hi => h i hi,fun h i hi => h hi⟩

theorem accepted_fibre (D E : Set Index) :
    Accepts D (fibre E) ↔ Small (E \ D) := by
  classical
  constructor
  · rintro ⟨K,⟨r,s⟩,h⟩
    refine ⟨r,fun i hi => s ?_⟩
    by_contra bad
    let x : Cube := fun j => if i = j then true else false
    have z : Set.EqOn x origin (K ∪ D) := by
      intro j m
      have ne : i ≠ j := fun e => (e.symm ▸ m : i ∈ K ∪ D).elim bad hi.2
      simp [x,ne,origin]
    have o := (point_fibre x E).mp (h x z) hi.1
    simp [x,origin] at o
  intro h
  refine ⟨_,h,fun x z => (point_fibre _ _).mpr (z.mono ?_)⟩
  exact fun i m => or_iff_not_imp_right.mpr fun d => ⟨m,d⟩

open Classical in
theorem price_fibre (D E : Set Index) :
    extension D (fibre E) = if Small (E \ D) then 1 else 0 := by
  simp only [extension_apply,accepted_fibre]

theorem order_iff (D E : Set Index) :
    (∀ Z, extension D Z ≤ extension E Z) ↔ Small (D \ E) := by
  constructor
  · intro h
    by_contra big
    have small : Small ∅ := small_of_countable Set.countable_empty
    simpa [price_fibre,small,big] using h (fibre D)
  intro h Z
  by_cases p : Accepts D Z
  · obtain ⟨K,k,c⟩ := p
    have q : Accepts E Z := by
      refine ⟨_,k.union h,fun x e => c x (e.mono ?_)⟩
      intro i hi
      exact hi.elim (fun a => .inl (.inl a)) fun a =>
        or_iff_not_imp_right.mpr fun b => .inr ⟨a,b⟩
    simp only [extension_apply,q,↓reduceIte]
    split <;> simp
  simp [extension_apply,p]

theorem same_iff (D E : Set Index) :
    extension D = extension E ↔ Small (D \ E) ∧ Small (E \ D) := by
  rw [← order_iff,← order_iff]
  exact ⟨fun e => by simp [e],fun ⟨h,k⟩ => SigmaValuation.ext fun Z => le_antisymm (h Z) (k Z)⟩


theorem accepts_univ (Z : Region) :
    Accepts Set.univ Z ↔ kernel (point origin) ≤ Z := by
  refine ⟨fun ⟨_,_,h⟩ => h origin (fun _ _ => rfl),fun h =>
    ⟨_,small_of_countable Set.countable_empty,fun x z => ?_⟩⟩
  have e : x = origin := funext fun i => z (Or.inr (Set.mem_univ i))
  exact e.symm ▸ h

theorem canonical : (extension Set.univ).IsCocontinuous := by
  classical
  intro s _ ne
  unfold IsCocontinuousOn
  apply le_antisymm
  · exact le_iInf₂ fun _ m => (extension _).mono (_root_.sInf_le m)
  by_cases h : kernel (point origin) ≤ InfSet.sInf s
  · obtain ⟨A,m⟩ := ne
    refine iInf₂_le_of_le A m ?_
    rw [extension_apply,extension_apply,ite_eq_left ((accepts_univ _).mpr h)]
    split <;> simp
  rw [le_sInf_iff] at h
  push Not at h
  obtain ⟨A,m,l⟩ := h
  refine iInf₂_le_of_le A m ?_
  rw [extension_apply,ite_eq_right (mt (accepts_univ _).mp l)]
  exact zero_le

private theorem outside (D : Set Index) : Set.univ \ D = Dᶜ := by ext; simp

theorem cocontinuous_iff (D : Set Index) :
    (extension D).IsCocontinuous ↔ Small Dᶜ := by
  have test : extension D = extension Set.univ ↔ Small Dᶜ := by
    have s := small_of_countable (S := ∅) Set.countable_empty
    simp [same_iff,s,outside]
  refine ⟨fun h => test.mp (h.open_ext canonical ((agrees D).trans (agrees _).symm)),?_⟩
  intro sm
  rw [test.mpr sm]
  exact canonical

theorem price_point (D : Set Index) :
    extension D (kernel (point origin)) = 1 ↔ Small Dᶜ := by
  constructor
  · intro h
    have l := (extension D).mono (show kernel (point origin) ≤ fibre Set.univ from
      (point_fibre _ _).mpr (fun _ _ => rfl))
    by_contra big
    simp [h,price_fibre,outside,big] at l
  intro sm
  rw [extension_apply]
  have e : Accepts D (kernel (point origin)) := by
    refine ⟨_,sm,fun x z => ?_⟩
    have eq : x = origin := funext fun i => z (or_iff_not_imp_right.mpr fun h => h)
    exact eq.symm ▸ le_rfl
  simp [e]

/-- Same observable probability. The two extensions disagree already
on the atom of the all-zero point. -/
theorem disagree_at_atom :
    ∃ ν ρ : SigmaValuation Region,
      ν.IsProbabilityValuation ∧ ρ.IsProbabilityValuation ∧
      ν.onOpens = dirac (point origin) ∧ ρ.onOpens = dirac (point origin) ∧
      ν.IsCocontinuous ∧ ¬ ρ.IsCocontinuous ∧
        ∃ A : Region, IsAtom A ∧ ν A = 1 ∧ ρ A = 0 := by
  have big : ¬ Small Set.univ := fun h =>
    h.missing.elim fun _ a => a (Set.mem_univ _)
  have bad : ¬ Small (∅ : Set Index)ᶜ := by simpa using big
  refine ⟨extension Set.univ,extension ∅,inferInstance,inferInstance,agrees _,agrees _,
    canonical,mt (cocontinuous_iff _).mp bad,_,(point origin).kernel_atom,
    (price_point _).mpr ((cocontinuous_iff _).mp canonical),?_⟩
  have h := mt (price_point _).mp bad
  rw [extension_apply] at h ⊢
  split <;> simp_all

end
end LocaleLean.Integration.WideCube
