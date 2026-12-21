/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CompactSublaws
import LocaleLean.Integration.CongruenceTransport
import LocaleLean.Integration.ExtensionCone

/-! # A sublaw of an image law lifts to a sublaw of the original

This holds for every σ-frame homomorphism. Finite constraints are
solved by successively splitting along the test and its complement.
Compactness for pointwise convergence then gives exact lifting.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
variable {μ : FiniteLaw X} {ν : FiniteLaw Y}

theorem realize_total (r : ℝ≥0∞) (l : r ≤ μ ⊤) :
    ∃ τ : FiniteLaw X, τ ≤ μ ∧ τ ⊤ = r := by
  by_cases z : μ ⊤ = 0
  · exact ⟨0,bot_le,(bot_unique (l.trans z.le)).symm⟩
  let t := r / μ ⊤
  have b : t ≤ 1 := (ENNReal.div_le_iff z (μ.ne_top ⊤)).mpr (by rwa [one_mul])
  have j : t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top b
  have k : 1 - t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  refine ⟨μ.scale t j,le_iff_exists.mpr ⟨μ.scale _ k,?_⟩,ENNReal.div_mul_cancel z (μ.ne_top ⊤)⟩
  ext x
  rw [add_apply,scale_apply,scale_apply,← add_mul,add_tsub_cancel_of_le b,one_mul]

def pushAlong (μ : FiniteLaw X) (g : Y →σ X) : FiniteLaw Y :=
  μ.transport (SigmaSublocale.coframe_pullback g)

theorem pushAlong_apply (μ : FiniteLaw X) (g : Y →σ X) (x : Y) :
    μ.pushAlong g x = μ (g x) := μ.transport_pullback g x

theorem pushAlong_top (μ : FiniteLaw X) (g : Y →σ X) :
    μ.pushAlong g ⊤ = μ ⊤ := μ.transport_top _

theorem pushAlong_add (μ τ : FiniteLaw X) (g : Y →σ X) :
    (μ + τ).pushAlong g = μ.pushAlong g + τ.pushAlong g := μ.transport_add _ _

variable (g : Y →σ X)

theorem pushAlong_keep (μ : FiniteLaw X) (y : Y) :
    ((Split.basic (g y)).keep μ).pushAlong g = (Split.basic y).keep (μ.pushAlong g) := by
  ext x
  rw [pushAlong_apply]
  change μ (g y ⊓ g x) = μ.pushAlong g (y ⊓ x)
  rw [pushAlong_apply,g.map_inf]

theorem pushAlong_drop (μ : FiniteLaw X) (y : Y) :
    ((Split.basic (g y)).drop μ).pushAlong g = (Split.basic y).drop (μ.pushAlong g) := by
  ext x
  rw [pushAlong_apply]
  change μ (g y ⊔ g x) - μ (g y) = μ.pushAlong g (y ⊔ x) - μ.pushAlong g y
  rw [pushAlong_apply,pushAlong_apply,g.map_sup]

theorem lift_finite (l : ν ≤ μ.pushAlong g) (s : Finset Y) :
    ∃ τ : FiniteLaw X, τ ≤ μ ∧ τ ⊤ = ν ⊤ ∧ ∀ y ∈ s, τ (g y) = ν y := by
  classical
  induction s using Finset.induction_on generalizing μ ν with
  | empty =>
    have t := eval_le l ⊤
    rw [pushAlong_top] at t
    obtain ⟨τ,k,e⟩ := realize_total _ t
    exact ⟨τ,k,e,by simp⟩
  | @insert y s _ ih =>
    let a := Split.basic y
    let b := Split.basic (g y)
    have c : a.keep ν ≤ (b.keep μ).pushAlong g :=
      (a.mono l).trans (pushAlong_keep g μ y).ge
    have d : a.drop ν ≤ (b.drop μ).pushAlong g :=
      (a.swap.mono l).trans (pushAlong_drop g μ y).ge
    obtain ⟨τ,k,e,r⟩ := ih c
    obtain ⟨σ,o,f,t⟩ := ih d
    refine ⟨τ + σ,(add_mono k o).trans (b.total μ).le,?_,?_⟩
    · rw [add_apply,e,f,← add_apply,a.total]
    intro x j
    rcases Finset.mem_insert.mp j with rfl|j
    · have u := full_iff.mpr ((carrier_mono k).trans (b.left _))
      rw [price_open] at u
      have v : σ (g x) = 0 := by
        apply bot_unique
        refine (eval_le o _).trans ?_
        change μ (g x ⊔ g x) - μ (g x) ≤ 0
        rw [sup_idem,tsub_self]
      rw [add_apply,u,v,add_zero,e]
      change ν (x ⊓ ⊤) = ν x
      rw [inf_top_eq]
    rw [add_apply,r _ j,t _ j,← add_apply,a.total]

/-- The image of the sublaw interval is exactly the target interval. -/
theorem lift_sublaw (l : ν ≤ μ.pushAlong g) :
    ∃ τ : FiniteLaw X, τ ≤ μ ∧ τ.pushAlong g = ν := by
  obtain ⟨τ,k,e⟩ := μ.realize_sublaw g ν fun s => by
    obtain ⟨τ,k,_,e⟩ := lift_finite g l s
    exact ⟨τ,k,e⟩
  exact ⟨τ,k,ext fun x => (τ.pushAlong_apply g x).trans (e x)⟩

theorem lift_decomposition {ρ : FiniteLaw Y} (e : μ.pushAlong g = ν + ρ) :
    ∃ τ σ : FiniteLaw X, μ = τ + σ ∧ τ.pushAlong g = ν ∧ σ.pushAlong g = ρ := by
  obtain ⟨τ,k,l⟩ := lift_sublaw g ((le_sum ν ρ).trans e.ge)
  obtain ⟨σ,rfl⟩ := le_iff_exists.mp k
  rw [pushAlong_add,l,add_comm,add_comm ν] at e
  exact ⟨τ,σ,rfl,l,cancel e⟩

end SigmaValuation.FiniteLaw
end
