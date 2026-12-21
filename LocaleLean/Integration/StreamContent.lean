/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StreamSymmetries
import Mathlib.MeasureTheory.Measure.Content
import LocaleLean.Integration.ClopenCuts
import LocaleLean.Integration.Product

/-! # From finite random-coin valuations to ordinary measures

The price of a compact set is the outer price of its Gδ region.
This gives a content, hence a Borel measure. Agreement on clopens
extends to all opens by σ-continuity. Absolute continuity follows
from the localic Borel–Cantelli theorem.
-/

namespace CantorSpace.ClosedNull
open TopologicalSpace MeasureTheory Filter NoAlarm NullPieces SigmaSublocale
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "m" => cantorMeasure
local notation "μ" => randomValuation

open LocaleLean.Integration SigmaValuation
open scoped ENNReal

/-- The two laws agree on ordinary open tests. -/
def Matches (ν : SigmaValuation X) (ρ : Measure Ω) : Prop :=
  ∀ u : V, ν (randomMap u) = ρ (u : Set Ω)

theorem matches_fair : Matches μ m := fun _ => rfl

namespace Matches
variable {ν η : SigmaValuation X} {ρ τ : Measure Ω}

theorem total (h : Matches ν ρ) : ν ⊤ = ρ Set.univ := by
  rw [← randomMap.map_top]
  exact h ⊤

theorem finite (h : Matches ν ρ) [IsFiniteValuation ν] : IsFiniteMeasure ρ :=
  ⟨h.total ▸ lt_top_iff_ne_top.mpr (ν.measure_ne_top ⊤)⟩

theorem law_eq (h : Matches ν ρ) (k : Matches η ρ) : ν = η := by
  apply SigmaValuation.ext
  intro u
  obtain ⟨v,rfl⟩ := randomMap_surjective u
  exact (h v).trans (k v).symm

theorem measure_eq [IsFiniteValuation ν] (h : Matches ν ρ) (k : Matches ν τ) : ρ = τ := by
  let _ := h.finite
  let _ := k.finite
  exact Measure.OuterRegular.ext_isOpen fun U o => (h ⟨U,o⟩).symm.trans (k ⟨U,o⟩)

theorem ac_of_ran_le [IsFiniteValuation ν] [IsFiniteValuation η]
    (h : Matches ν ρ) (k : Matches η τ) (le : Random.ran ν ≤ Random.ran η) : ρ ≪ τ := by
  let _ := h.finite
  let _ := k.finite
  intro A z
  by_contra bad
  obtain ⟨δ,pos,bound⟩ := Random.uniform_of_ran_le η ν random_fitted le
    (ENNReal.toReal_pos bad (measure_ne_top ρ A))
  obtain ⟨U,sub,o,lt⟩ := A.exists_isOpen_lt_of_lt _ (z.trans_lt (ENNReal.ofReal_pos.mpr pos))
  specialize bound (openSub (randomMap ⟨U,o⟩))
  rw [η.outerSub_openSub,ν.outerSub_openSub,h _,k _] at bound
  exact (bound (ENNReal.toReal_lt_of_lt_ofReal lt)).not_ge
    (ENNReal.toReal_mono (measure_ne_top ρ U) (measure_mono sub))

theorem ac [IsFiniteValuation ν] (h : Matches ν ρ) : ρ ≪ m :=
  h.ac_of_ran_le matches_fair (by
    rw [(Random.ran_eq_top_iff _ random_fitted).mpr randomValuation_faithful]
    exact le_top)

end Matches

/-- The Gδ test of membership in a compact set of streams. -/
def compactTest (K : Compacts Ω) : Test := ⟨K,K.isCompact.isClosed.isGδ⟩

variable (ν : SigmaValuation X)

def price (K : Compacts Ω) : ℝ≥0∞ := ν.outerSub (compactTest K).realize.val

theorem price_add (K D : Compacts Ω) :
    price ν K + price ν D = price ν (K ⊔ D) +
      ν.outerSub ((compactTest K).realize.val ⊓ (compactTest D).realize.val) := by
  have eq := (((compactTest K).rep.union (compactTest D).rep).eq_iff
    (compactTest (K ⊔ D)).rep).mpr .rfl
  unfold price
  rw [ν.outerSub_modular random_fitted,eq]

variable [IsFiniteValuation ν]

theorem price_finite (K : Compacts Ω) : price ν K ≠ ⊤ :=
  ne_top_of_le_ne_top (ν.measure_ne_top _) (ν.outerSub_le_top _)

def content : Content Ω where
  toFun K := (price ν K).toNNReal
  mono' K D le := ENNReal.toNNReal_mono (price_finite ν D) (ν.outerSub_mono
    (((compactTest K).rep.le_iff (compactTest D).rep).mpr (Eventually.of_forall fun _ => @le _)))
  sup_disjoint' K D hd _ _ := by
    have z := ((compactTest K).rep.inter (compactTest D).rep).bot_iff.mpr
      (show Small ((K : Set Ω) ∩ D) by
        rw [Set.disjoint_iff_inter_eq_empty.mp hd]
        exact Small.empty)
    rw [← ENNReal.toNNReal_add (price_finite ν K) (price_finite ν D),price_add,z,
      ν.outerSub_bot,add_zero]
  sup_le' K D := by
    rw [← ENNReal.toNNReal_add (price_finite ν K) (price_finite ν D)]
    apply ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨price_finite ν K, price_finite ν D⟩)
    rw [price_add]
    exact le_self_add

/-- Ordinary Borel measure encoding a finite localic law. -/
def ordinary : Measure Ω := (content ν).measure

theorem ordinary_clopen (c : Clopen V) :
    ν (randomMap c.elt) = ordinary ν (c.elt : Set Ω) := by
  let K : Compacts Ω := ⟨c.elt,(closed_elt c).isCompact⟩
  have eq := ((compactTest K).rep.eq_iff (Rep.basic c.elt)).mpr .rfl
  rw [ordinary,Content.measure_apply _ c.elt.isOpen.measurableSet,Content.outerMeasure_opens]
  refine Eq.trans ?_ ((content ν).innerContent_of_isCompact K.isCompact c.elt.isOpen).symm
  change ν (randomMap c.elt) = (↑(price ν K).toNNReal : ℝ≥0∞)
  rw [ENNReal.coe_toNNReal (price_finite ν K),price,eq,ν.outerSub_openSub]

theorem matches_ordinary : Matches ν (ordinary ν) := by
  intro u
  obtain ⟨C,rfl⟩ := cantor_clopen_cover u
  change (ν.map randomMap) _ = (ofMeasure (ordinary ν)) _
  rw [ClopenCuts.cost_union C,ClopenCuts.cost_union C]
  exact congrArg _ (funext fun i => ordinary_clopen ν (ClopenCuts.start C i))

instance : IsFiniteMeasure (ordinary ν) := (matches_ordinary ν).finite

theorem ordinary_ac : ordinary ν ≪ m := (matches_ordinary ν).ac

end
end CantorSpace.ClosedNull
