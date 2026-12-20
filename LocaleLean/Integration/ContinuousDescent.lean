/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CongruenceTransport

/-! # Descent of continuous valuations through a frame quotient

A valuation constant on fibres induces a continuous valuation.
A monotone section lifts directed families. Neither preservation
of joins nor preservation of meets by the section is assumed.
-/

open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
namespace ContinuousDescent
variable {D E : Type*} [Order.Frame D] [Order.Frame E] (f : D →σ E)
  (joins : ∀ S, f (sSup S) = sSup (f '' S)) (onto : Function.Surjective f)

def lift (y : E) := sSup {x | f x ≤ y}

theorem mono : Monotone (lift f) :=
  fun _ _ k => sSup_le_sSup (fun _ l => le_trans l k)

include joins onto

theorem right (y : E) : f (lift f y) = y := by
  rw [lift,joins]
  obtain ⟨x,rfl⟩ := onto y
  refine le_antisymm (sSup_le ?_) (le_sSup (Set.mem_image_of_mem f (show
    x ∈ {z | f z ≤ f x} from le_rfl)))
  rintro _ ⟨u,l,rfl⟩
  exact l

variable (μ : SigmaValuation D) (c : ∀ x y, f x = f y → μ x = μ y)
include c

theorem agrees (x : D) : μ (lift f (f x)) = μ x := c _ _ (right f joins onto _)

def law : SigmaValuation E where
  toFun y := μ (lift f y)
  map_bot' := (c _ _ ((right f joins onto ⊥).trans f.map_bot.symm)).trans μ.map_bot
  monotone' := μ.mono.comp (mono f)
  modular' x y := by
    rw [μ.modular]
    exact congrArg₂ (· + ·)
      (c _ _ (by rw [f.map_sup,right f joins onto,right f joins onto,right f joins onto]))
      (c _ _ (by rw [f.map_inf,right f joins onto,right f joins onto,right f joins onto]))
  σcontinuous' a m := by
    have v : μ (lift f (σSup a)) = μ (σSup (lift f ∘ a)) := by
      apply c
      rw [right f joins onto,f.map_σSup]
      simp only [Function.comp_apply,right f joins onto]
    exact v.trans (μ.σcontinuous ((mono f).comp m))

theorem continuous (h : μ.IsContinuous) : (law f joins onto μ c).IsContinuous := by
  intro S d n
  have v : μ (lift f (sSup S)) = μ (sSup (lift f '' S)) := by
    apply c
    rw [right f joins onto,joins,Set.image_image]
    simp only [right f joins onto,Set.image_id']
  have l := h _ (d.mono_comp (mono f)) (n.image _)
  rw [iSup_image] at l
  exact v.trans l

omit c in
theorem finite (μ : FiniteLaw D) (h : μ.val.IsContinuous)
    (k : ∀ x y, f x = f y → μ x = μ y) :
    ∃ ν : FiniteLaw E, ν.val.IsContinuous ∧ ∀ x, ν (f x) = μ x :=
  ⟨⟨law f joins onto μ.val k,⟨μ.ne_top _⟩⟩,
    continuous f joins onto μ.val k h,agrees f joins onto μ.val k⟩

end ContinuousDescent
end SigmaValuation
end
