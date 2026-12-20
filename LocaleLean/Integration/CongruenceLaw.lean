/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CarrierTest
import LocaleLean.Congruence.Thm251

/-! # A continuous valuation on the full congruence frame

A finite law on a σ-frame X always extends to the frame of all
congruences along the canonical closed congruence embedding. The
direction of the order matters. This construction uses filtered
meets of regions, independently of continuity of the Boolean price
on increasing sequences of regions.
-/

open scoped ENNReal
open SigmaCompleteLattice OrderDual
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "D" => (SigmaSublocale X)ᵒᵈ

theorem price_bound (μ : FiniteLaw X) (A : SigmaSublocale X) : μ.price A ≤ μ ⊤ :=
  (μ.price_mono le_top).trans_eq μ.price_top

/-- The mass lost on imposing the congruence. -/
def lost (μ : FiniteLaw X) (a : D) : ℝ≥0∞ := μ ⊤ - μ.price (ofDual a)

theorem lost_add (μ : FiniteLaw X) (a : D) : μ.lost a + μ.price (ofDual a) = μ ⊤ :=
  tsub_add_cancel_of_le (μ.price_bound _)

theorem lost_sSup (μ : FiniteLaw X) (S : Set D) (d : DirectedOn (· ≤ ·) S)
    (ne : S.Nonempty) : μ.lost (sSup S) = ⨆ a ∈ S, μ.lost a := by
  let T : Set (SigmaSublocale X) := toDual ⁻¹' S
  change μ ⊤ - μ.price (sInf T) = ⨆ a ∈ T, μ ⊤ - μ.price a
  rw [μ.price_cocontinuous T d ne]
  simp only [ENNReal.sub_iInf]

def congruenceLaw (μ : FiniteLaw X) : FiniteLaw D where
  val := {
    toFun := μ.lost
    map_bot' := by change μ ⊤ - μ.price ⊤ = 0; rw [price_top,tsub_self]
    monotone' := fun _ _ h => tsub_le_tsub_left (μ.price_mono h) _
    modular' := by
      intro a b
      let w (a : D) := μ.price (ofDual a)
      have e (c d : D) : (μ.lost c + μ.lost d) + (w c + w d) = μ ⊤ + μ ⊤ := by
        rw [add_add_add_comm,μ.lost_add,μ.lost_add]
      have k : w a + w b = w (a ⊔ b) + w (a ⊓ b) := by
        rw [add_comm (w (a ⊔ b))]
        exact μ.price_modular _ _
      apply (ENNReal.add_left_inj (show w a + w b ≠ ∞ from
        ENNReal.add_ne_top.mpr ⟨μ.price_ne_top _,μ.price_ne_top _⟩)).mp
      exact (e a b).trans (by rw [k]; exact (e _ _).symm)
    σcontinuous' := by
      intro f m
      have e : σSup f = sSup (Set.range f) :=
        le_antisymm (σSup_le _ _ fun n => le_sSup (Set.mem_range_self n))
          (sSup_le (by rintro _ ⟨n,rfl⟩; exact le_σSup f n))
      rw [e,μ.lost_sSup _ m.directed_le.directedOn_range (Set.range_nonempty _),iSup_range] }
  finite := ⟨ne_top_of_le_ne_top (μ.ne_top ⊤) tsub_le_self⟩

theorem congruence_apply (μ : FiniteLaw X) (a : D) :
    μ.congruenceLaw a = μ ⊤ - μ.price (ofDual a) := rfl

@[simp] theorem congruence_top (μ : FiniteLaw X) : μ.congruenceLaw ⊤ = μ ⊤ := by
  change μ ⊤ - μ.price ⊥ = _
  rw [price_bot,tsub_zero]

theorem congruence_continuous (μ : FiniteLaw X) : μ.congruenceLaw.val.IsContinuous :=
  μ.lost_sSup

theorem congruence_closed (μ : FiniteLaw X) (x : X) :
    μ.congruenceLaw (toDual (closedSub x)) = μ x := by
  change μ ⊤ - μ.price (closedSub x) = _
  rw [price_closed,ENNReal.sub_sub_cancel (μ.ne_top _) (μ.mono le_top)]

theorem price_of_congruence (μ : FiniteLaw X) (A : SigmaSublocale X) :
    μ.price A = μ ⊤ - μ.congruenceLaw (toDual A) :=
  (ENNReal.sub_sub_cancel (μ.ne_top _) (μ.price_bound A)).symm

theorem congruence_add (μ ν : FiniteLaw X) :
    (μ + ν).congruenceLaw = μ.congruenceLaw + ν.congruenceLaw := by
  ext a
  apply (ENNReal.add_left_inj ((μ + ν).price_ne_top (ofDual a))).mp
  change (μ + ν).lost a + _ = μ.lost a + ν.lost a + _
  rw [lost_add,price_add,add_add_add_comm,lost_add,lost_add]
  rfl

theorem congruence_mono : Monotone (congruenceLaw (X := X)) := by
  intro μ ν l
  obtain ⟨ρ,rfl⟩ := le_iff_exists.mp l
  rw [congruence_add]
  exact le_sum _ _

end SigmaValuation.FiniteLaw
end
