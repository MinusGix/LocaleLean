/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandSwitch
import LocaleLean.Integration.CoinBands
import LocaleLean.Integration.NullSymmetry
import LocaleLean.Integration.BeyondGDelta
import LocaleLean.Integration.MarkedFaces

/-! # A fair involution of probabilities with no action on regions

A nonempty rare part gives an unrepresented event. Localize the usual
bit toggle along that event on one side of the bit and its image on
the other. The resulting involution sends the bit to a band which is
not represented by any complemented region.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
namespace CantorSpace.ProbabilityAlgebra
open LocaleLean.Integration NoAlarm FiniteLaw
open SigmaSublocale (openSub closedSub)
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "B" => FiniteLaw.Band X
local notation "D" => ProbabilityLaw X
local notation "M" => MeasureAlgebra cantorMeasure
open NullPieces ProbabilityLaw

theorem sound : Order.PartitionSound L := (Order.hitTests_regions random_basis).sound

theorem missing : ∃ V : B, V ∉ Band.marks X := by
  have r := (Random.null_iff_rare _ random_fitted randomValuation_faithful _).mp densest_null
  obtain ⟨w,_,_,_,S,h⟩ :=
    Band.missing_marks (μ := fair.finite) strict sound densest_nonempty r
  exact ⟨_,h⟩

def toggle (i : ℕ) : CompleteLatticeHom B B :=
  bandMap (Order.IsCoframeMap.of_iso (Toggle.action {i}))

theorem toggle_bit (i : ℕ) (x : X) :
    toggle i (Band.observations X x) = Band.observations X (Toggle.flip {i} x) := by
  rw [toggle,Band.observation_apply,bandMap_region,Toggle.action_open]
  rfl

theorem toggle_twice (i : ℕ) : Function.Involutive (toggle i) := by
  have e : (toggle i).comp (toggle i) = CompleteLatticeHom.id B := by
    apply Band.complete_ext
    intro x
    rw [CompleteLatticeHom.comp_apply,toggle_bit,toggle_bit,Toggle.flip_twice]
    rfl
  exact fun V => DFunLike.congr_fun e V

theorem toggle_fair (i : ℕ) (U : B) : fair.onBands (toggle i U) = fair.onBands U := by
  have e : pushBands (toggle i) fair = fair := by
    apply ProbabilityLaw.ext
    intro x
    rw [pushBands_observation,toggle_bit,onBands_observation]
    exact Toggle.flip_mass _ _
  rw [← pushBands_price,e]

theorem toggle_split (i : ℕ) :
    toggle i (Band.observations X (bit i)) = (Band.observations X (bit i))ᶜ := by
  rw [toggle_bit]
  have h := Toggle.bit_split {i} i (Set.mem_singleton _)
  apply IsCompl.eq_compl
  apply IsCompl.symm
  exact IsCompl.of_eq
    (by rw [← SigmaFrameHom.map_inf,h.inf_eq_bot,SigmaFrameHom.map_bot])
    (by rw [← SigmaFrameHom.map_sup,h.sup_eq_top,SigmaFrameHom.map_top])

theorem bad_bit (i : ℕ) : ∃ T : B ≃o B, Function.Involutive T ∧
    (∀ V, fair.onBands (T V) = fair.onBands V) ∧
    T (Band.observations X (bit i)) ∉ Band.marks X :=
  Band.bad_switch (ρ := fair.onBands.val) (toggle_twice i) (toggle_fair i)
    ⟨_,Band.mark_open _⟩ (toggle_split i) missing

/-- The numerical fair law is fixed. No coframe endomorphism induces the
action on probabilities, even if observability of its values is ignored. -/
theorem nonlifting_involution (i : ℕ) :
    ∃ E : D ≃ D, Function.Involutive E ∧ E fair = fair ∧
      (∀ p q, E (mix p q) = mix (E p) (E q)) ∧
      E ⁻¹' (face (Band.observations X (bit i))).val ∉ markedFaces X ∧
      ¬ ∃ G : L → L, ∃ k : Order.IsCoframeMap G, transport k = E := by
  obtain ⟨T,d,m,b⟩ := bad_bit i
  let E := bandAction T
  have a : E ⁻¹' (face (Band.observations X (bit i))).val ∉ markedFaces X := by
    have r : E ⁻¹' (face (Band.observations X (bit i))).val =
        (face (T (Band.observations X (bit i)))).val := by
      ext p
      rw [Set.mem_preimage,← onBands_one,← onBands_one]
      exact iff_of_eq (congrArg (· = 1) (bandAction_price T p _))
    rw [r,marked_iff]
    exact b
  refine ⟨E,?_,?_,bandAction_mix T,a,?_⟩
  · intro p
    apply onBands_injective
    apply ProbabilityLaw.ext
    intro U
    change (bandAction T (bandAction T p)).onBands U = _
    rw [bandAction_price,bandAction_price,d]
  · exact onBands_injective (ProbabilityLaw.ext fun U => (bandAction_price T _ U).trans (m U))
  rintro ⟨G,k,l⟩
  apply a
  rw [← l]
  exact ((transport_faces k).2 _ (marked_iff.mpr ⟨_,Band.mark_open _⟩)).1

end
end CantorSpace.ProbabilityAlgebra
