/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CarriedLaw

/-! # Boolean outer price without fittedness

The cost of a region is the total mass of its greatest dominated
law, equivalently the infimum of the costs of its constructible
supersets. It is always modular and cocontinuous. The continuity
from below required of a σ-valuation is a separate issue.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X : Type*} [SigmaFrame X]

open SigmaSublocale.Constructible (above)
variable {A B : SigmaSublocale X} {μ ν : FiniteLaw X}

/-- Price using finite Boolean neighborhoods, without fittedness. -/
def price (μ : FiniteLaw X) (A : SigmaSublocale X) : ℝ≥0∞ := μ.part A ⊤

@[simp] theorem price_top (μ : FiniteLaw X) : μ.price ⊤ = μ ⊤ := by rw [price,part_top]
@[simp] theorem price_bot (μ : FiniteLaw X) : μ.price ⊥ = 0 := by simp [price]

theorem price_ne_top (μ : FiniteLaw X) (A : SigmaSublocale X) : μ.price A ≠ ∞ :=
  (μ.part A).ne_top _

theorem price_mono (μ : FiniteLaw X) : Monotone μ.price :=
  fun _ _ l => eval_le (μ.part_mono l) ⊤

theorem price_add (μ ν : FiniteLaw X) (A : SigmaSublocale X) :
    (μ + ν).price A = μ.price A + ν.price A := by simp only [price,part_add,add_apply]

@[simp] theorem price_open (μ : FiniteLaw X) (u : X) : μ.price (openSub u) = μ u := by
  simp [price]

@[simp] theorem price_closed (μ : FiniteLaw X) (u : X) :
    μ.price (closedSub u) = μ ⊤ - μ u := by simp [price]

theorem price_part (μ : FiniteLaw X) (A B : SigmaSublocale X) :
    (μ.part A).price B = μ.price (A ⊓ B) := by rw [price,price,part_part]

theorem price_cut (μ : FiniteLaw X) (A : SigmaSublocale X) (u : X) :
    μ.price (A ⊓ openSub u) = μ.part A u := by rw [← price_part,price_open]

theorem price_modular (μ : FiniteLaw X) (A B : SigmaSublocale X) :
    μ.price A + μ.price B = μ.price (A ⊔ B) + μ.price (A ⊓ B) := by
  rw [add_comm (μ.price (A ⊔ B))]
  exact congrArg (fun p : FiniteLaw X => p ⊤) (μ.part_modular A B)

theorem price_cocontinuous (μ : FiniteLaw X) (s : Set (SigmaSublocale X))
    (d : DirectedOn (· ≥ ·) s) (ne : s.Nonempty) : μ.price (sInf s) = ⨅ x ∈ s, μ.price x := by
  have : Nonempty s := ne.to_subtype
  have k : Directed (· ≥ ·) (fun i : s => i.val) := by
    intro i j
    obtain ⟨x,m,l,r⟩ := d i.val i.property j.val j.property
    exact ⟨⟨x,m⟩,l,r⟩
  rw [sInf_eq_iInf',iInf_subtype']
  exact μ.part_iInf_apply k _

theorem price_envelope (μ : FiniteLaw X) (A : SigmaSublocale X) :
    μ.price A = ⨅ B ∈ above A, μ.price B := μ.part_envelope A ⊤

theorem price_approx (μ : FiniteLaw X) {r : ℝ≥0∞} (lt : μ.price A < r) :
    ∃ C, Constructible C ∧ A ≤ C ∧ μ.price C < r := by
  rw [price_envelope] at lt
  obtain ⟨C,l⟩ := iInf_lt_iff.mp lt
  obtain ⟨m,h⟩ := iInf_lt_iff.mp l
  exact ⟨C,m.1,m.2,h⟩

theorem price_le_outer (μ : FiniteLaw X) (A : SigmaSublocale X) :
    μ.price A ≤ μ.val.outerSub A := by
  refine le_iInf fun u => le_iInf fun l => ?_
  exact (μ.price_mono l).trans (μ.price_open u).le

theorem price_zero_iff :
    μ.price A = 0 ↔ ∀ ν : FiniteLaw X, ν ≤ μ → ν.carrier ≤ A → ν = 0 := by
  constructor
  · intro z ν h l
    exact eq_zero_of_top (bot_unique ((eval_le (le_part.mpr ⟨h,l⟩) ⊤).trans z.le))
  intro h
  rw [price,h _ (part_le _ _) (part_carrier _ _),zero_apply]

/-- Equal total mass under domination forces equality of the two laws. -/
theorem eq_of_total (l : μ ≤ ν) (e : μ ⊤ = ν ⊤) : μ = ν := by
  obtain ⟨ρ,rfl⟩ := le_iff_exists.mp l
  have z : ρ ⊤ = 0 := (ENNReal.add_right_inj (μ.ne_top ⊤)).mp
    (e.symm.trans (add_zero _).symm)
  rw [eq_zero_of_top z,add_zero]

theorem full_iff : μ.price A = μ ⊤ ↔ μ.carrier ≤ A :=
  ⟨fun h => part_eq_iff.mp (eq_of_total (part_le _ _) h),
    fun l => by rw [price,part_eq_iff.mpr l]⟩

theorem carrier_price (μ : FiniteLaw X) : μ.price μ.carrier = μ ⊤ := full_iff.mpr le_rfl

theorem price_compare (μ : FiniteLaw X) (A B : SigmaSublocale X) :
    μ.price (A ⊓ B) = μ.price A ↔ (μ.part A).carrier ≤ B := by
  rw [← price_part]
  exact full_iff

end SigmaValuation.FiniteLaw
end
