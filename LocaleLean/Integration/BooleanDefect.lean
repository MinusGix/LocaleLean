/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CarrierTest

/-! # An exact obstruction to extending a finite law

The defect of an increasing union of complemented tests is its
intersection with the meet of their complements. The union can
overlap that meet. The overlap is always rare. Its Boolean price is
exactly the jump in continuity. For faithful laws, extension is
equivalent to vanishing on every rare region.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X : Type*} [SigmaFrame X]

variable {c d : ℕ → SigmaSublocale X} (μ : FiniteLaw X)

/-- The part of a join lying on the negative side of every term. -/
def overlap (c d : ℕ → SigmaSublocale X) := σSup c ⊓ ⨅ i, d i

theorem overlap_rare (e : ∀ i, IsCompl (c i) (d i)) : Order.IsRare (overlap c d) := by
  intro Z h
  have l : σSup c ≤ Z := by
    apply σSup_le
    intro i
    apply (e i).left_le_iff.mpr
    rw [codisjoint_iff,sup_comm]
    exact top_unique (h.trans (sup_le_sup_right (inf_le_right.trans (iInf_le d i)) _))
  exact h.trans (sup_le (inf_le_left.trans l) le_rfl)

theorem complement_inf (mc : Monotone c) (e : ∀ i, IsCompl (c i) (d i)) :
    μ.price (⨅ i, d i) = μ ⊤ - ⨆ i, μ.price (c i) := by
  have anti : Antitone d := fun i j h =>
    (e i).le_right_iff.mpr ((e j).disjoint.symm.mono_right (mc h))
  have dir : Directed (· ≥ ·) d :=
    fun i j => ⟨max i j,anti (le_max_left _ _),anti (le_max_right _ _)⟩
  change μ.part (⨅ i, d i) ⊤ = _
  rw [μ.part_iInf_apply dir,ENNReal.sub_iSup (μ.ne_top ⊤)]
  refine iInf_congr fun i => ?_
  change μ.price _ = _
  rw [ENNReal.sub_eq_of_eq_add (μ.price_ne_top (c i)) (show μ ⊤ =
    μ.price (d i) + μ.price (c i) from by
      rw [← μ.price_disjoint (e i).disjoint.symm,(e i).symm.sup_eq_top,price_top])]

/-- A numerical identity, valid whether or not an extension exists. -/
theorem jump (mc : Monotone c) (e : ∀ i, IsCompl (c i) (d i)) :
    μ.price (σSup c) = (⨆ i, μ.price (c i)) + μ.price (overlap c d) := by
  have m := μ.price_modular (σSup c) (⨅ i, d i)
  rw [sup_comm,join_complements (fun i => (e i).symm),price_top] at m
  have l : (⨆ i, μ.price (c i)) ≤ μ ⊤ :=
    _root_.iSup_le fun i => (μ.price_mono le_top).trans μ.price_top.le
  apply (ENNReal.add_left_inj (μ.price_ne_top (⨅ i, d i))).mp
  rw [m,add_right_comm (⨆ i, μ.price (c i)),μ.complement_inf mc e,add_tsub_cancel_of_le l]
  rfl

theorem boolean_iff_overlap : μ.BooleanContinuity ↔
    ∀ c d : ℕ → SigmaSublocale X, Monotone c → (∀ i, Constructible (c i)) →
      (∀ i, IsCompl (c i) (d i)) → μ.price (overlap c d) = 0 := by
  rw [boolean_iff_tests]
  constructor
  · intro h c d mc t e
    have k := μ.jump mc e
    rw [← h c mc t] at k
    exact (ENNReal.add_right_inj (μ.price_ne_top _)).mp (k.symm.trans (add_zero _).symm)
  intro h c mc t
  choose d e _ using fun i => SigmaSublocale.Constructible.complement (t i)
  rw [μ.jump mc e,h c d mc t e,add_zero]

theorem boolean_of_rare (zero : ∀ A, Order.IsRare A → μ.price A = 0) :
    μ.BooleanContinuity :=
  μ.boolean_iff_overlap.mpr fun _ _ _ _ e => zero _ (overlap_rare e)

theorem faithful_iff_rare (faith : Random.IsFaithful μ.val) :
    μ.BooleanContinuity ↔ ∀ A, Order.IsRare A → μ.price A = 0 := by
  refine ⟨fun h A r => (h.zero_iff_rare A).mpr ?_,μ.boolean_of_rare⟩
  rw [μ.carrier_top.mpr faith]
  exact r

/-- A faithful finite law extends exactly when none of its nonzero
sublaws is carried by a rare region. -/
theorem faithful_iff_carriers (faith : Random.IsFaithful μ.val) :
    (∃ ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = μ.val) ↔
      ∀ ν : FiniteLaw X, ν ≤ μ → Order.IsRare ν.carrier → ν = 0 := by
  rw [← faithful_iff_extension faith,μ.faithful_iff_rare faith]
  constructor
  · exact fun h ν l r => price_zero_iff.mp (h _ r) ν l le_rfl
  intro h A r
  exact price_zero_iff.mpr fun ν l k => h ν l fun B t => r B (t.trans (sup_le_sup_right k _))

end SigmaValuation.FiniteLaw
end
