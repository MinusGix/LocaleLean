/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MixtureOrder
import LocaleLean.Integration.ClosedDensity

/-! # The abstract observable logic of probabilities

Only the set of probabilities, the midpoint operation, and the
relation of having the same observable zeros are used for the
reconstruction. A faithful finite law suffices on the original
σ-frame. A separate theorem works with all probabilities on regions.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] (ρ : SigmaValuation X)

/-- Observable zeros form a σ-ideal, even for infinite valuations. -/
def zeroIdeal : SigmaIdeal X where
  carrier := {x | ρ x = 0}
  down_closed := fun _ _ l m => bot_unique ((ρ.mono l).trans (le_of_eq m))
  bot_mem := ρ.map_bot
  σSup_mem := by
    intro f m
    change ρ (σSup f) = 0
    rw [σSup_eq_σSup_partialSup,ρ.σcontinuous (partialSup_mono _)]
    apply bot_unique
    apply iSup_le
    intro i
    induction i with
    | zero => simp
    | succ n h =>
      rw [partialSup_succ]
      exact (ρ.map_sup _ _).trans (by rw [show ρ (f n) = 0 from m n,zero_add]; exact h)

@[simp] theorem mem_zeroIdeal {x : X} : x ∈ ρ.zeroIdeal ↔ ρ x = 0 := Iff.rfl

theorem zero_σSup (f : ℕ → X) : ρ (σSup f) = 0 ↔ ∀ n, ρ (f n) = 0 :=
  ⟨fun k n => ρ.zeroIdeal.down_closed' (le_σSup _ n) k,ρ.zeroIdeal.σSup_mem f⟩

theorem zero_sup (x y : X) : ρ (x ⊔ y) = 0 ↔ ρ x = 0 ∧ ρ y = 0 :=
  ⟨fun k => ⟨ρ.zeroIdeal.down_closed' le_sup_left k,ρ.zeroIdeal.down_closed' le_sup_right k⟩,
    fun h => ρ.zeroIdeal.sup_mem h.1 h.2⟩

end SigmaValuation

/-- Bundled probability σ-valuations. -/
structure ProbabilityLaw (L : Type*) [SigmaCompleteLattice L] where
  val : SigmaValuation L
  prob : val.IsProbabilityValuation

namespace ProbabilityLaw
variable {L : Type*} [SigmaCompleteLattice L]
variable {p q : ProbabilityLaw L}

attribute [instance] prob
instance : CoeFun (ProbabilityLaw L) (fun _ => L → ℝ≥0∞) := ⟨fun p => p.val⟩

@[ext] theorem ext (e : ∀ u, p u = q u) : p = q := by
  cases p
  cases q
  congr 1
  exact SigmaValuation.ext e

@[simp] theorem top (p : ProbabilityLaw L) : p ⊤ = 1 := p.prob.measure_top

@[simp] theorem bot (p : ProbabilityLaw L) : p ⊥ = 0 := p.val.map_bot

theorem bound (p : ProbabilityLaw L) (u : L) : p u ≤ 1 :=
  (p.val.mono le_top).trans_eq p.top

def mix (p q : ProbabilityLaw L) : ProbabilityLaw L :=
  ⟨p.val.midpoint q.val,inferInstance⟩

theorem mix_apply (p q : ProbabilityLaw L) (u : L) : mix p q u = (p u + q u) * 2⁻¹ := rfl

theorem mix_zero (p q : ProbabilityLaw L) (u : L) :
    mix p q u = 0 ↔ p u = 0 ∧ q u = 0 := by
  rw [mix_apply,mul_eq_zero,add_eq_zero]
  simp

def zeroSet (u : L) := {p : ProbabilityLaw L | p u = 0}

theorem antitone : Antitone (zeroSet (L := L)) :=
  fun _ _ l p k => bot_unique ((p.val.mono l).trans (le_of_eq k))

theorem empty : zeroSet (⊤ : L) = ∅ := by
  ext p
  simp [zeroSet]

def Same (p q : ProbabilityLaw L) := ∀ u, p u = 0 ↔ q u = 0

theorem inclusion : Inclusion mix Same (zeroSet (L := L)) := by
  intro p q
  simp only [Same,mix_zero,iff_self_and,zeroSet,Set.mem_ofPred_eq]

section Observations
variable {X : Type*} [SigmaFrame X]
variable (μ : SigmaValuation X) [μ.IsFiniteValuation] (faith : Random.IsFaithful μ)

theorem greatest (p : ProbabilityLaw X) (pr : SigmaFrame.HasPrincipalIdeals X) :
    ∃ x : X, RepresentsAt zeroSet p x := by
  let I := p.val.zeroIdeal
  obtain ⟨x,m,h⟩ := pr I
  exact ⟨x,fun y => ⟨fun k => h y k,fun l => I.down_closed' l m⟩⟩

include faith

theorem realize {x : X} (k : x ≠ ⊤) :
    ∃ p : ProbabilityLaw X, RepresentsAt zeroSet p x := by
  let ν := μ.restrictClosed x
  have := (show ν.IsFiniteValuation from
    ⟨ne_top_of_le_ne_top (μ.measure_ne_top _) (μ.restrictClosed_le _ _)⟩)
  have z (y : X) : ν y = 0 ↔ y ≤ x := by
    change μ (x ⊔ y) - μ x = 0 ↔ _
    rw [tsub_eq_zero_iff_le]
    exact ⟨fun l => le_sup_right.trans
      (faith _ _ le_sup_left (le_antisymm (μ.mono le_sup_left) l)).ge,
      fun l => by rw [sup_eq_left.mpr l]⟩
  refine ⟨⟨ν.normalize,ν.normalize_probability (fun e => k (top_unique ((z _).mp e)))⟩,?_⟩
  intro y
  exact (ν.normalize_zero).trans (z y)

theorem reconstruction : Represents mix Same (zeroSet (L := X)) :=
  (represents_iff inclusion antitone empty).mpr
    ⟨fun p => greatest p faith.principalIdeals,fun _ k => realize μ faith k⟩

end Observations

section Regions
open Observable
variable {X : Type*} [SigmaFrame X] {S : Set (SigmaSublocale X)}
  (μ : SigmaValuation X) [μ.IsFiniteValuation] (fit : SigmaSublocale.IsFitted X)
  (faith : Random.IsFaithful μ) (h : KernelFamily S)

def On (S : Set L) (p q : ProbabilityLaw L) := ∀ x ∈ S, p x = 0 ↔ q x = 0

theorem on_inclusion (S : Set L) : Inclusion mix (On S) (zeroSet ∘ (Subtype.val : S → L)) := by
  intro p q
  simp only [On,mix_zero,iff_self_and,Function.comp_apply,zeroSet,Set.mem_ofPred_eq]
  exact ⟨fun k x => k _ x.property,fun k x m => k ⟨x,m⟩⟩

include fit faith h

theorem region_reconstruction :
    Represents mix (On S) (zeroSet ∘ (Subtype.val : S → SigmaSublocale X)) := by
  let := h.logic
  refine (represents_iff (on_inclusion S) (antitone.comp_monotone (Subtype.mono_coe _))
    empty).mpr
    ⟨fun p => ?_,fun x m => ?_⟩
  · exact ⟨⟨_,h.zero_open_mem μ fit faith p.val⟩,fun y =>
      h.zero_on_iff μ fit faith p.val y.property⟩
  have k : x.val ≠ ⊤ := fun t => m (Subtype.ext t)
  exact ⟨⟨_,μ.offRegion_probability fit faith k⟩,fun y =>
    μ.offRegion_complemented fit faith (h.complemented _ y.property)⟩

end Regions

end ProbabilityLaw
end
