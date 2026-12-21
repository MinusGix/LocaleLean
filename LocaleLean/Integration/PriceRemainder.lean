/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ClosedMeets

/-! # The part outside all finite-price opens

A region is covered by countably many finite-price opens precisely
when it misses the remainder. Every finite price of an extension
continuous on filtered families with a finite member splits into the
supremum of its local prices and its price on the remainder.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub closedSub openSub_inf openSub_mono openSub_bot openSub_top)
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}
variable {A B : SigmaSublocale X}

def slice (ρ : SigmaValuation (SigmaSublocale X)) (h : Distributes B) :
    SigmaValuation (SigmaSublocale X) where
  toFun A := ρ (A ⊓ B)
  map_bot' := by simp
  monotone' := fun _ _ l => ρ.mono (inf_le_inf_right _ l)
  modular' Z W := by rw [ρ.modular,inf_sup_right,inf_inf_inf_comm,inf_idem]
  σcontinuous' f m := by
    rw [h]
    exact ρ.σcontinuous (f := fun i => f i ⊓ B) (fun _ _ l => inf_le_inf_right _ (m l))

theorem slice_apply (ρ : SigmaValuation (SigmaSublocale X)) (h : Distributes B) (A) :
    ρ.slice h A = ρ (A ⊓ B) := rfl

theorem slice_cocontinuous {ρ : SigmaValuation (SigmaSublocale X)}
    (c : ρ.IsCocontinuousOnFinite) (h : Distributes B) :
    (ρ.slice h).IsCocontinuousOnFinite := by
  rintro S d ne ⟨C,m,fin⟩
  let f := fun A => A ⊓ B
  have dir : DirectedOn (· ≥ ·) (f '' S) :=
    d.mono_comp fun _ _ l => inf_le_inf_right _ l
  have e := c _ dir (ne.image f) ⟨_,Set.mem_image_of_mem f m,fin⟩
  have eq : sInf (f '' S) = sInf S ⊓ B := by
    refine le_antisymm (le_inf (le_sInf fun y l =>
      (sInf_le (Set.mem_image_of_mem f l)).trans inf_le_left)
      ((sInf_le (Set.mem_image_of_mem f m)).trans inf_le_right)) (le_sInf ?_)
    rintro _ ⟨y,l,rfl⟩
    exact inf_le_inf_right _ (sInf_le l)
  unfold IsCocontinuousOn at e
  rw [eq,iInf_image] at e
  exact e

def remainder (μ : SigmaValuation X) := closedMeet (fun u : μ.Patch => u.val)

theorem remainder_distributes (μ : SigmaValuation X) : Distributes μ.remainder :=
  closedMeet_distributes _

theorem covered_iff_disjoint : A ∈ μ.covered ↔ Disjoint A μ.remainder := by
  have : Nonempty μ.Patch := ⟨⟨⊥,by simp⟩⟩
  constructor
  · intro h
    obtain ⟨u,_,k,l⟩ := covered_seq h
    exact disjoint_of_cover (fun v : μ.Patch => v.val) (fun n => ⟨u n,k n⟩) l
  intro d
  obtain ⟨f,l⟩ := cover_of_disjoint (fun v : μ.Patch => v.val) d
  exact μ.covered_lower l (covered_join fun n => (f n).property)

theorem remainder_zero_iff (μ : SigmaValuation X) : μ.remainder = ⊥ ↔ μ.IsSigmaFiniteValuation := by
  rw [← covered_top_iff,covered_iff_disjoint,disjoint_iff,top_inf_eq]

theorem remainder_price {ρ : SigmaValuation (SigmaSublocale X)}
    (c : ρ.IsCocontinuousOnFinite) (fin : ρ A ≠ ∞) :
    ρ (A ⊓ μ.remainder) = ⨅ u : μ.Patch, ρ (A ⊓ closedSub u.val) := by
  have : Nonempty μ.Patch := ⟨⟨⊥,by simp⟩⟩
  let f (u : μ.Patch) := A ⊓ closedSub u.val
  have d : DirectedOn (· ≥ ·) (Set.range f) := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    let t : μ.Patch := ⟨u.val ⊔ v.val,sup_finite u.property v.property⟩
    exact ⟨f t,Set.mem_range_self _,inf_le_inf_left _ (SigmaSublocale.closedSub_anti le_sup_left),
      inf_le_inf_left _ (SigmaSublocale.closedSub_anti le_sup_right)⟩
  obtain ⟨u⟩ := ‹Nonempty μ.Patch›
  have e := c _ d (Set.range_nonempty _) ⟨f u,Set.mem_range_self _,
    (ρ.mono inf_le_left).trans_lt (lt_top_iff_ne_top.mpr fin)⟩
  unfold IsCocontinuousOn at e
  rw [sInf_range,iInf_range] at e
  rw [remainder,closedMeet,inf_iInf]
  exact e

theorem split_finite (ρ : Extensions μ) (c : ρ.val.IsCocontinuousOnFinite)
    (fin : ρ.val A ≠ ∞) :
    ρ.val A = (PatchFamily.ofExtension ρ).sum A + ρ.val (A ⊓ μ.remainder) := by
  have : Nonempty μ.Patch := ⟨⟨⊥,by simp⟩⟩
  have e : ρ.val (A ⊓ μ.remainder) = ρ.val A - (PatchFamily.ofExtension ρ).sum A := by
    rw [remainder_price c fin,PatchFamily.sum_apply,ENNReal.sub_iSup fin]
    apply iInf_congr
    intro u
    have k := ρ.val.cut_add (openSub_isCompl_closedSub u.val) A
    have j : ρ.val (A ⊓ openSub u.val) ≠ ∞ := ne_top_of_le_ne_top fin (ρ.val.mono inf_le_left)
    change _ = ρ.val A - ρ.val (A ⊓ openSub u.val)
    rw [← k,cut_apply,cut_apply,ENNReal.add_sub_cancel_left j]
  rw [e,add_tsub_cancel_of_le (PatchFamily.sum_bound ρ A)]

end SigmaValuation
end
