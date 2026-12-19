/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ConditioningFitted

/-! # Pricing an open event forces exactly its missing complement -/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.Conditioning
open SigmaValuation Reals LowerFunction
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} [IsFiniteValuation μ] {ν : SigmaValuation Y} [IsFiniteValuation ν]
  (fit : IsFitted X) (fy : IsFitted Y) (hν : Random.IsFaithful ν)
  (h : X →σ Y) (hm : ∀ U, ν (h U) = μ U) (U : X)

omit [IsFiniteValuation ν] in
theorem event_version {V : Y} (hc : IsCompl (h U) V) :
    Version h hm (SignedLayer.event μ U) (Clopen.χ ⟨h U, V, hc⟩) := by
  let p : IntegrablePair μ := ⟨𝟙ₒ U, 0, by rw [layerIntegral_indicator]; exact μ.measure_ne_top _,
    by simp⟩
  let S : Clopen Y := ⟨h U, V, hc⟩
  refine ⟨p, rfl, ?_⟩
  have r := (p.pullback h hm).represents_sub (NonnegFunction.char S) 0
    (by rw [NonnegFunction.toLower_char]; exact (pullback_indicator h U).symm)
    (by simp [IntegrablePair.pullback, p])
  rw [NonnegFunction.toC_zero, sub_zero, NonnegFunction.toC_char] at r
  exact r

include fit fy hν in
theorem event_cut {F : C Y} (r : Version h hm (SignedLayer.event μ U) F)
    {q : ℚ} (hq : 0 ≤ q) (hq' : q < 1) : F (upperRay q) = h U := by
  obtain ⟨V, hc⟩ := complemented μ fit U
  let S : Clopen (Hull μ fit) := ⟨_, V, hc⟩
  have e : price fit (SignedLayer.event μ U) = S.χ :=
    Version.unique fit (faithful μ fit) (price_spec fit _) (event_version _ _ U hc)
  have cut : S.χ (upperRay q) = embed μ fit U := by
    have eq := congrArg (fun f : 𝓛₊ _ => f.above q) (NonnegFunction.toLower_char S)
    change (NonnegFunction.char S).toLower.above q = (𝟙ₒ S.elt).above q at eq
    rw [NonnegFunction.toLower_above, NonnegFunction.toC_char, indicator_above,
      ite_eq_right hq.not_gt, ite_eq_left hq'] at eq
    exact eq
  apply injective_of_faithful ν fy hν
  have a := DFunLike.congr_fun (comparison fit fy hν r).symm (upperRay q)
  rw [e] at a
  exact a.trans ((congrArg (extend fit fy h hm) cut).trans (extend_embed fit fy h hm U))

include fit fy hν in
theorem event_complement {F : C Y} (r : Version h hm (SignedLayer.event μ U) F) :
    IsCompl (h U) (F (lowerRay (1/2))) := by
  constructor
  · apply disjoint_iff.mpr
    rw [← event_cut fit fy hν h hm U r (q := 1/2) (by norm_num) (by norm_num),
      ← map_inf, upperRay_inf_lowerRay_of_le le_rfl, F.map_bot]
  · apply codisjoint_iff.mpr
    rw [← event_cut fit fy hν h hm U r le_rfl zero_lt_one, ← F.map_sup,
      upperRay_sup_lowerRay_of_lt (by norm_num), F.map_top]

include fit fy hν in
theorem event_iff :
    (∃ F, Version h hm (SignedLayer.event μ U) F) ↔ ∃ V, IsCompl (h U) V :=
  ⟨fun ⟨_, r⟩ => ⟨_, event_complement fit fy hν h hm U r⟩,
   fun ⟨_, hc⟩ => ⟨_, event_version h hm U hc⟩⟩

variable (μ) in
/-- Request the price of just one event. -/
def oneEvent (U : X) : Unit → L¹ₗ μ := fun _ => SignedLayer.event μ U

variable (μ) in
theorem new_complement : IsCompl (base fit (oneEvent μ U) U)
    (readout fit (oneEvent μ U) () (lowerRay (1/2))) :=
  event_complement fit (fitted fit _) (law_faithful fit _) _ _ U (readout_version fit _ ())

include fy hν hm in
theorem factors_iff_complement :
    (∃! k : Space fit (oneEvent μ U) →σ Y,
      (∀ W, k (base fit (oneEvent μ U) W) = h W) ∧
      ∀ A, ν (k A) = law fit (oneEvent μ U) A) ↔ ∃ V, IsCompl (h U) V := by
  constructor
  · rintro ⟨k, ⟨hb, hk⟩, _⟩
    exact (event_iff fit fy hν h hm U).mp ⟨_, (readout_version fit (oneEvent μ U) ()).lift
      k hk h hm hb (law_faithful fit _)⟩
  · rintro ⟨V, hc⟩
    exact factors fit _ fy hν h hm (fun _ => _) (fun _ => event_version h hm U hc)

end
end LocaleLean.Integration.Conditioning
