/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StreamContent
import LocaleLean.Integration.CoframeLaws

/-! # Finite laws on the random coin locale

A bijection with finite Borel measures absolutely continuous with
respect to fair coins. It preserves pointwise domination and total mass.
Inclusion of random cores is ordinary absolute continuity. Inverse
image on regions acts by ordinary pushforward on laws.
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

/-- A dominated measure coequalizes the random quotient. -/
def localLaw (ρ : Measure Ω) (h : ρ ≪ m) : SigmaValuation X :=
  (ofMeasure ρ).descend (Random.ran cantorValuation) fun a b e => by
    have eq : randomMap a = randomMap b := SigmaSublocale.Quotient.mk_eq_mk.mpr e
    exact measure_congr (ae_eq_set.mpr
      ⟨h ((randomMap_le_iff a b).mp eq.le),h ((randomMap_le_iff b a).mp eq.ge)⟩)

theorem matches_localLaw (ρ : Measure Ω) (h : ρ ≪ m) : Matches (localLaw ρ h) ρ :=
  fun _ => rfl

instance (ρ : Measure Ω) (h : ρ ≪ m) [IsFiniteMeasure ρ] :
    IsFiniteValuation (localLaw ρ h) :=
  ⟨(matches_localLaw ρ h).total.trans_ne (MeasureTheory.measure_ne_top ρ _)⟩

instance (ρ : Measure Ω) (h : ρ ≪ m) [IsProbabilityMeasure ρ] :
    IsProbabilityValuation (localLaw ρ h) :=
  ⟨(matches_localLaw ρ h).total.trans measure_univ⟩

instance (ν : SigmaValuation X) [IsProbabilityValuation ν] :
    IsProbabilityMeasure (ordinary ν) :=
  ⟨(matches_ordinary ν).total.symm.trans IsProbabilityValuation.measure_top⟩

/-- All finite laws. The inverse descends the ordinary open valuation. -/
def finiteLaws : {ν : SigmaValuation X // IsFiniteValuation ν} ≃
    {ρ : Measure Ω // IsFiniteMeasure ρ ∧ ρ ≪ m} where
  toFun ν := by
    let _ := ν.property
    exact ⟨ordinary ν.val,inferInstance,ordinary_ac ν.val⟩
  invFun ρ := by
    let _ := ρ.property.1
    exact ⟨localLaw ρ.val ρ.property.2,inferInstance⟩
  left_inv ν := by
    let _ := ν.property
    exact Subtype.ext ((matches_localLaw _ (ordinary_ac ν.val)).law_eq (matches_ordinary ν.val))
  right_inv ρ := by
    let _ := ρ.property.1
    exact Subtype.ext ((matches_ordinary (localLaw ρ.val ρ.property.2)).measure_eq
      (matches_localLaw ρ.val ρ.property.2))

namespace Matches
variable {ν η : SigmaValuation X} {ρ τ : Measure Ω}
  [IsFiniteValuation ν] [IsFiniteValuation η]

theorem mass (h : Matches ν ρ) {A : Set Ω} {Z : L} (a : Rep A Z) :
    ν.outerSub Z = ρ A := by
  let _ := h.finite
  apply le_antisymm
  · by_contra! lt
    obtain ⟨U,le,o,small⟩ := A.exists_isOpen_lt_of_lt _ lt
    let w : V := ⟨U,o⟩
    have t := ν.outerSub_le_of_le ((a.le_iff (Rep.basic w)).mpr
      (Eventually.of_forall fun _ => @le _))
    exact small.not_ge (t.trans (h w).le)
  apply _root_.le_iInf₂
  intro u le
  obtain ⟨v,rfl⟩ := randomMap_surjective u
  change ρ A ≤ ν (randomMap v)
  rw [h v]
  have z := h.ac (((subset_iff_small _ _).mp ((a.le_iff (Rep.basic v)).mp le)).null)
  exact (measure_sdiff_null z).ge.trans (measure_mono (by
    rintro x ⟨mem,good⟩
    exact Classical.byContradiction fun bad => good ⟨mem,bad⟩))

omit [IsFiniteValuation ν] in
theorem le_iff (h : Matches ν ρ) (k : Matches η τ) :
    (∀ u, ν u ≤ η u) ↔ ρ ≤ τ := by
  let _ := k.finite
  constructor
  · intro le
    apply Measure.le_iff'.mpr
    intro A
    rw [A.measure_eq_iInf_isOpen τ]
    refine _root_.le_iInf fun U => _root_.le_iInf fun sub => _root_.le_iInf fun op => ?_
    let v : V := ⟨U,op⟩
    exact (measure_mono sub).trans ((h v).ge.trans ((le _).trans (k v).le))
  intro le u
  obtain ⟨v,rfl⟩ := randomMap_surjective u
  rw [h v,k v]
  exact Measure.le_iff'.mp le _

theorem ran_le_iff (h : Matches ν ρ) (k : Matches η τ) :
    Random.ran ν ≤ Random.ran η ↔ ρ ≪ τ := by
  refine ⟨h.ac_of_ran_le k,fun ac => (Random.ran_le_iff_null η random_fitted ν).mpr ?_⟩
  intro Z z
  obtain ⟨q,le,gd⟩ := null_gdelta_envelope η ⟨Z,z⟩
  obtain ⟨A,a⟩ := Rep.exists_set gd
  exact bot_unique ((ν.outerSub_mono le).trans
    ((h.mass a).trans (ac ((k.mass a).symm.trans q.property))).le)

theorem faithful_iff (h : Matches ν ρ) : Random.IsFaithful ν ↔ m ≪ ρ := by
  rw [← matches_fair.ran_le_iff h,← Random.ran_eq_top_iff ν random_fitted,
    (Random.ran_eq_top_iff _ random_fitted).mpr randomValuation_faithful,top_le_iff]

variable {f : Ω → Ω} {e : L ≃o L}

theorem push {F : L → L} (h : Matches ν ρ) (r : Pulls f F) (mf : Measurable f) :
    Matches (r.coframe.law ν random_fitted) (ρ.map f) := by
  intro u
  rw [Measure.map_apply mf u.isOpen.measurableSet]
  exact h.mass (r.opens u)

theorem along (h : Matches ν ρ) (r : Represents f e) (mf : Measurable f) :
    Matches (ν.along random_fitted e) (ρ.map f) := by
  intro u
  rw [Measure.map_apply mf u.isOpen.measurableSet]
  exact h.mass (r.opens u)

omit [IsFiniteValuation η] in
theorem transport_iff (h : Matches ν ρ) (k : Matches η τ) (r : Represents f e)
    (mf : Measurable f) :
    (∀ A, ν.outerSub (e A) = η.outerSub A) ↔ MeasurePreserving f ρ τ := by
  rw [ν.outer_agree_iff random_fitted e random_fitted]
  change (∀ u, ν.along random_fitted e u = η u) ↔ _
  constructor
  · intro eq
    exact ⟨mf, (h.along r mf).measure_eq ((SigmaValuation.ext eq).symm ▸ k)⟩
  intro mp u
  exact DFunLike.congr_fun ((h.along r mf).law_eq (mp.map_eq.symm ▸ k)) u

end Matches

theorem Pulls.ac {f : Ω → Ω} {F : L → L} (h : Pulls f F)
    (mf : Measurable f) : (m).map f ≪ m := (matches_fair.push h mf).ac

/-- Automatic nonsingularity for measurable representatives. -/
theorem Represents.ac {f : Ω → Ω} {e : L ≃o L} (h : Represents f e)
    (mf : Measurable f) : (m).map f ≪ m := (matches_fair.along h mf).ac

end
end CantorSpace.ClosedNull
