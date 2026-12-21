/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BoundaryFamily
import LocaleLean.Integration.DecisionTrace
import LocaleLean.Integration.QuestionCount
import LocaleLean.Integration.CoinUpperRecognition
import LocaleLean.Integration.CountableExtension

/-! # At most continuum many boundary patterns per complemented order -/

open scoped ENNReal
open Order SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
local notation "p" => randomValuation.outerSub
namespace Separation
variable {R S T U V : SigmaSublocale RandomOpens}
open IntervalWitness UpperRecovery
local notation "P" => randomValuation.nullAbove
local notation "Q" => randomValuation.exactAbove
local notation "faith" => randomValuation_faithful
local notation "fit" => random_fitted
local notation "gen" => random_clopen_cover
local notation "basis" => random_basis
open Quotients
namespace Spectra

local notation "RealCode" => Set ℕ
local notation "Tags" => Set (Set ℕ)
scoped instance upperFact (A : L) : Fact (A ≤ ⊤) := ⟨le_top⟩
local notation "C" => (fun A : L => ComplementedOrder (Set.Icc A ⊤))

/-- The whole regular boundaries absorbed by the base. -/
def pattern (A : L) : Set L := {R | ￢￢R = R ∧ R ⊓ ￢R ≤ A}

def patterns (T : L) : Set (Set L) :=
  {s | ∃ A, IsRare A ∧ Nonempty (C A ≃o C T) ∧ s = pattern A}

theorem codes (r : IsRare T) : Nonempty (↥(patterns T) ↪ RealCode) := by
  classical
  let M := ↥(Set.Icc T ⊤)
  let e := OrderIso.refl M
  let := (coframe le_top e).quotientCoframe (onto le_top e)
  have b := basis_regions X
  have t := hitTests_regions basis
  have cc := FiniteLaw.complemented_ccc faithful
  have c := clopen_codes e b cc r LimitCoin.complemented_codes
  obtain ⟨f⟩ := coframe_codes basis c
  have w (s : patterns T) : ∃ H : {F : L → M // IsCoframeMap F},
      s.val = {R | ￢￢R = R ∧ IntervalWitness.trace H R} := by
    obtain ⟨A,h,⟨i⟩,k⟩ := s.property
    let d := OrderIso.refl ↥(Set.Icc A ⊤)
    let := (coframe le_top d).quotientCoframe (onto le_top d)
    let j := ((ComplementedOrder.clopen _).trans i).trans (ComplementedOrder.clopen _).symm
    obtain ⟨H,u⟩ := copy_trace d b h SigmaSublocale.countableMeets_bot t.sound (sound e b t) j
    refine ⟨H,?_⟩
    rw [k]
    exact Set.ext fun R => and_congr_right (u R)
  choose H z using w
  refine ⟨⟨fun s => f (H s),fun {a d} h => ?_⟩⟩
  apply Subtype.ext
  rw [z a,z d,f.injective h]

theorem recover (u : BoundaryFamily T) (a : Tags) (i : RealCode) :
    u.event i ∈ pattern (u.part a) ↔ i ∈ a :=
  (and_iff_right (u.regular i)).trans (u.read a i)

end Spectra
end Separation
end CantorSpace.NullPieces
end
