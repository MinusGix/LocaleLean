/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExactMaps
import LocaleLean.Integration.StreamRegions
import LocaleLean.Integration.RegularLogic
import LocaleLean.Congruence.Thm251

/-! # The σ-frame opposite to the Gδ regions

On a fitted σ-frame this is the part of the congruence frame with
countable witnesses. Its original tests become complemented and the
complements generate the entire new logic by countable joins.
-/

open SigmaCompleteLattice SigmaValuation LocaleLean.Integration
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X

@[ext] structure Delta (X : Type*) [SigmaFrame X] where
  region : SigmaSublocale X
  gdelta : region.IsGDelta

namespace Delta

def view (a : Delta X) := OrderDual.toDual a.region

theorem view_injective : Function.Injective (view (X := X)) :=
  fun _ _ h => Delta.ext h

instance : PartialOrder (Delta X) := PartialOrder.lift view view_injective

theorem ofOpen (x : X) : IsGDelta (openSub x) :=
  ⟨fun _ => x,by rw [SigmaSublocale.iInf_eq_sInf,Set.range_const]; exact _root_.sInf_singleton.symm⟩

theorem ofMeet (f : ℕ → Delta X) : IsGDelta (⨅ i, (f i).region) := by
  have e := IsGDelta.iInf (G := fun i => (f i).region) fun i => (f i).gdelta
  rwa [SigmaSublocale.iInf_eq_sInf] at e

instance : SigmaFrame (Delta X) where
  inf a b := ⟨_,a.gdelta.binary_sup b.gdelta⟩
  sup a b := ⟨a.region ⊓ b.region,by
    let f : ℕ → Delta X := fun i => if i = 0 then a else b
    have e : (⨅ i, (f i).region) = a.region ⊓ b.region := by
      refine le_antisymm (le_inf ?_ ?_) (_root_.le_iInf fun i => ?_)
      · exact _root_.iInf_le (fun i => (f i).region) 0
      · exact _root_.iInf_le (fun i => (f i).region) 1
      simp only [f]
      split
      · exact inf_le_left
      exact inf_le_right
    exact e ▸ ofMeet f⟩
  top := ⟨⊥,by rw [← openSub_bot]; exact ofOpen _⟩
  bot := ⟨⊤,by rw [← openSub_top]; exact ofOpen _⟩
  inf_le_left := fun _ _ => le_sup_left (α := L)
  inf_le_right := fun _ _ => le_sup_right (α := L)
  le_inf := fun _ _ _ h k => sup_le (α := L) h k
  le_sup_left := fun _ _ => inf_le_left (α := L)
  le_sup_right := fun _ _ => inf_le_right (α := L)
  sup_le := fun _ _ _ h k => le_inf (α := L) h k
  le_top := fun _ => bot_le (α := L)
  bot_le := fun _ => le_top (α := L)
  σSup f := ⟨_,ofMeet f⟩
  le_σSup f i := _root_.iInf_le (fun j => (f j).region) i
  σSup_le _ _ h := _root_.le_iInf (α := L) h
  inf_σSup_le a f := (sup_iInf_eq a.region fun i => (f i).region).ge

def forget : Delta X →σ (SigmaSublocale X)ᵒᵈ where
  toFun := view
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_σSup' _ := rfl

theorem region_le {a b : Delta X} : a.region ≤ b.region ↔ b ≤ a := Iff.rfl

def positive (x : X) : Delta X := ⟨_,ofOpen x⟩

variable (fit : IsFitted X)

def embed (fit : IsFitted X) : X →σ Delta X where
  toFun x := ⟨closedSub x,gdelta_of_complemented fit ⟨_,closedSub_isCompl_openSub x⟩⟩
  map_inf' a b := Delta.ext (closedSub_inf a b)
  map_top' := Delta.ext (by classical exact CongruenceFrame.closedSub_top)
  map_bot' := Delta.ext closedSub_bot
  map_σSup' f := Delta.ext ((closedSub_σSup_iInf f).trans (iInf_eq_sInf _))

theorem partners (x : X) : IsCompl (embed fit x) (positive x) :=
  IsCompl.of_eq (Delta.ext (closedSub_isCompl_openSub x).sup_eq_top)
    (Delta.ext (closedSub_isCompl_openSub x).inf_eq_bot)

theorem generate (d : Delta X) : ∃ u : ℕ → X, d = σSup fun i => positive (u i) := by
  obtain ⟨u,e⟩ := d.gdelta
  rw [SigmaSublocale.iInf_eq_sInf] at e
  exact ⟨u,Delta.ext e⟩

include fit in
theorem clopen : ClopenGenerated (Delta X) := by
  intro d
  obtain ⟨u,rfl⟩ := generate d
  exact ⟨fun i => ⟨_,_,(partners fit (u i)).symm⟩,rfl⟩

end Delta
end SigmaSublocale
end
