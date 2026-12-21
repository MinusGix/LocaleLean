/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LikelihoodTests
import LocaleLean.Integration.StreamSupport
import LocaleLean.Integration.StreamTilt

/-! # Local price spectra are ordinary images of supports

Compactness is essential here. One direction uses small neighborhoods
of a stream. In the other direction, confining all prices on a region
confines the likelihood ratio at every point of its closed support.
-/

namespace CantorSpace.ClosedNull
open TopologicalSpace MeasureTheory Filter NoAlarm NullPieces SigmaSublocale
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "m" => cantorMeasure

open LocaleLean.Integration SigmaValuation
open scoped ENNReal
open Order.Likelihood

namespace ContinuousRatio
variable {ν η : SigmaValuation X} [IsFiniteValuation ν] [IsFiniteValuation η]
  {w : Ω → ℝ≥0∞} (h : ContinuousRatio ν η w) (faith : Random.IsFaithful ν)
  {a b : ℝ≥0∞} {Z : L}
include h

theorem local_band (u : V) (hw : ∀ x ∈ u, w x ∈ Set.Icc a b) :
    Band ν.outerSub η.outerSub a b (openSub (randomMap u)) := by
  intro B le c
  obtain ⟨A,r⟩ := Rep.exists_set (gdelta_of_complemented random_fitted c)
  have s := r.inter (Rep.basic u)
  rw [inf_eq_left.mpr le] at s
  rw [(matches_ordinary ν).mass s,(matches_ordinary η).mass s,← h.law,withDensity_apply']
  constructor
  · rw [← setLIntegral_const]
    exact setLIntegral_mono h.cont.measurable (fun x hx => (hw x hx.2).1)
  rw [← setLIntegral_const]
  exact setLIntegral_mono measurable_const (fun x hx => (hw x hx.2).2)

/-- Witnesses inside every band around a supported value. -/
theorem near {x : Ω} (hx : x ∈ support Z) (c : IsComplemented Z)
    (l : a < w x) (r : w x < b) :
    ∃ A ≤ Z, A ≠ ⊥ ∧ IsComplemented A ∧ Band ν.outerSub η.outerSub a b A := by
  let u : V := ⟨w ⁻¹' Set.Ioo a b, isOpen_Ioo.preimage h.cont⟩
  exact ⟨_,inf_le_left,hx u ⟨l,r⟩,c.inf ⟨_,openSub_isCompl_closedSub _⟩,
    fun _ le => h.local_band u (fun _ hy => Set.Ioo_subset_Icc_self hy) _
      (le.trans inf_le_right)⟩

include faith

theorem within (c : IsComplemented Z) (bd : Band ν.outerSub η.outerSub a b Z)
    {x : Ω} (hx : x ∈ support Z) : w x ∈ Set.Icc a b := by
  have meet {s t} (hs : s < w x) (ht : w x < t) : a ≤ t ∧ s ≤ b := by
    obtain ⟨A,le,nz,comp,localBd⟩ := h.near hx c hs ht
    have p : ν.outerSub A ≠ 0 := fun z => nz
      ((Random.null_iff_no_complemented ν random_fitted faith A).mp z _ le_rfl comp)
    have f := ne_top_of_le_ne_top (ν.measure_ne_top _) (ν.outerSub_le_top A)
    obtain ⟨lo,hi⟩ := bd A le comp
    obtain ⟨lo',hi'⟩ := localBd A le_rfl comp
    exact ⟨le_of_not_gt fun bad => (ENNReal.mul_lt_mul_left p f bad).not_ge (lo.trans hi'),
      le_of_not_gt fun bad => (ENNReal.mul_lt_mul_left p f bad).not_ge (lo'.trans hi)⟩
  constructor
  · by_contra! lt
    obtain ⟨t,lt,gt⟩ := exists_between lt
    exact gt.not_ge (meet (pos_iff_ne_zero.mpr (h.positive x)) lt).1
  by_contra! lt
  obtain ⟨s,lt,gt⟩ := exists_between lt
  exact lt.not_ge (meet gt (lt_top_iff_ne_top.mpr (h.finite x))).2

theorem spectrum_eq (c : IsComplemented Z) :
    spectrum ν.outerSub η.outerSub Z = w '' support Z := by
  ext t
  constructor
  · rintro ⟨pos,fin,at_t⟩
    have closed := ((closed_support Z).isCompact.image h.cont).isClosed
    rw [← closed.closure_eq, mem_closure_iff_nhds]
    intro U mem
    obtain ⟨a,b,⟨l,r⟩,sub⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' ⟨_,pos⟩ ⟨_,fin⟩).mp mem
    obtain ⟨a',l₁,l₂⟩ := exists_between l
    obtain ⟨b',r₁,r₂⟩ := exists_between r
    obtain ⟨A,le,nz,comp,band⟩ := at_t _ _ l₂ r₁
    obtain ⟨x,hx⟩ := support_nonempty nz
    obtain ⟨lo,hi⟩ := h.within faith comp band hx
    exact ⟨w x,sub ⟨l₁.trans_le lo,hi.trans_lt r₂⟩,x,support_mono le hx,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨pos_iff_ne_zero.mpr (h.positive x),lt_top_iff_ne_top.mpr (h.finite x),
    fun _ _ => h.near hx c⟩

/-- If the ratio fails to separate two streams, only clopens constant
on those fibers pass the test. -/
theorem split_iff (Z : L) :
    Split ν.outerSub η.outerSub Z ↔
      ∃ W, IsCompl Z W ∧ Disjoint (w '' support Z) (w '' support W) := by
  unfold Split
  apply exists_congr
  intro W
  exact and_congr_right fun c => by
    rw [h.spectrum_eq faith ⟨_,c⟩,h.spectrum_eq faith ⟨_,c.symm⟩]

end ContinuousRatio
end
end CantorSpace.ClosedNull
