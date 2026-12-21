/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.CoframeMaps
import LocaleLean.Integration.RegularLogic

/-! # The image of a system satisfying the local join laws

Identifying indistinguishable observations gives a quotient σ-frame
embedded in the lattice. Regularity passes to this image.
-/

open Order SigmaCompleteLattice
noncomputable section
namespace Observable.LocalLaws
variable {Y : Type*} [SigmaFrame Y] {M : Type*} [CompleteLattice M]
    {o : Y → M} (h : LocalLaws o)

abbrev Image := (h.region ⊤).Quotient
abbrev project : Y →σ h.Image := SigmaSublocale.Quotient.mkHom (h.region ⊤)

def read : h.Image → M := Quotient.lift o (by
  intro a b e
  exact (top_inf_eq (o a)).symm.trans (e.trans (top_inf_eq _)))

theorem read_project (y : Y) : h.read (h.project y) = o y := rfl

theorem onto : Function.Surjective h.project :=
  fun x => SigmaSublocale.Quotient.inductionOn (motive := fun y => ∃ a, h.project a = y)
    x fun y => ⟨y,rfl⟩

theorem read_injective : Function.Injective h.read := by
  intro x y
  obtain ⟨u,rfl⟩ := h.onto x
  obtain ⟨v,rfl⟩ := h.onto y
  intro e
  apply SigmaSublocale.Quotient.mk_eq_mk.mpr
  exact congrArg (⊤ ⊓ ·) e

theorem read_range : Set.range h.read = Set.range o := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := h.onto y
    exact ⟨z,rfl⟩
  rintro ⟨z,rfl⟩
  exact ⟨h.project z,rfl⟩

theorem read_laws : LocalLaws h.read where
  bot := h.bot
  top := h.top
  inf x y := by
    obtain ⟨u,rfl⟩ := h.onto x
    obtain ⟨v,rfl⟩ := h.onto y
    exact h.inf u v
  join z f := by
    choose t e using fun n => h.onto (f n)
    have eq : (fun n => h.project (t n)) = f := funext e
    rw [← eq,← h.project.map_σSup,h.read_project]
    exact h.join z t

end Observable.LocalLaws

theorem SigmaFrameHom.regular_range {Y Z : Type*} [SigmaFrame Y] [SigmaFrame Z]
    [IsRegularσFrame Y] (f : Y →σ Z) (sur : Function.Surjective f) : IsRegularσFrame Z := by
  constructor
  intro z
  obtain ⟨y,rfl⟩ := sur z
  obtain ⟨s,r,e⟩ := IsRegularσFrame.exists_rather_below y
  refine ⟨fun n => f (s n),fun n => ?_,(congrArg f e).trans (f.map_σSup s)⟩
  obtain ⟨t,a,b⟩ := r n
  exact ⟨f t,by rw [← f.map_inf,a,f.map_bot],by rw [← f.map_sup,b,f.map_top]⟩

end
