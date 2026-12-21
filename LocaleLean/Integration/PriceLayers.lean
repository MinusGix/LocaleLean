/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IntervalFilters
import LocaleLean.Integration.CommonEnvelope

/-! # Reconstruction from zero increments

The lower endpoint can have any price. The upper endpoint need
not be complemented. The envelope and filter theorem holds on
any σ-frame, without a global reconstruction assumption.
-/

open Order SigmaSublocale
noncomputable section
namespace SigmaValuation
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] (μ : SigmaValuation X)
  {A B : SigmaSublocale X}
local notation "L" => SigmaSublocale X

/-- The relative null pieces in an interval. -/
def samePrice (A B : L) : Set L :=
  {Z | Z ∈ Set.Icc A B ∧ μ.outerSub Z = μ.outerSub A}

/-- The countably testable relative null pieces. -/
def relativeExact (A B : L) : Set (μ.samePrice A B) :=
  {z | RelativeTests z.val B}

theorem samePrice_family (A B : L) : IntervalFamily (μ.samePrice A B) A B where
  inside _ h := h.1
  lower x y h :=
    ⟨⟨x,y.trans h.1.2⟩,le_antisymm ((μ.outerSub_mono y).trans h.2.le) (μ.outerSub_mono x)⟩

theorem samePrice_basis (A B : L) : MeetBasis (μ.relativeExact A B) := by
  apply (μ.samePrice_family A B).basis (basis_regions X) isLindelof_sigmaSublocale_dual
  intro z
  obtain ⟨G,⟨u,rfl⟩,l,e⟩ := μ.gdelta_envelope z.val
  have h := le_inf z.property.1.2 l
  have a := (μ.outerSub_mono (inf_le_right (a := B))).trans e.le
  refine ⟨⟨_,⟨z.property.1.1.trans h,inf_le_left⟩,?_⟩,h,?_⟩
  · exact (le_antisymm a (μ.outerSub_mono h)).trans z.property.2
  exact ⟨_,fun i => ⟨_,openSub_isCompl_closedSub (u i)⟩,
    congrArg (B ⊓ ·) (iInf_eq_sInf _)⟩

theorem relativeExact_iff (z : μ.samePrice A B) :
    RelativeTests z.val B ↔ HasCountableMeetWitness z :=
  (μ.samePrice_basis A B).mem_iff z

def relativeFilters (A B : L) : μ.samePrice A B ≃o SigmaFilter (μ.relativeExact A B) :=
  (μ.samePrice_basis A B).orderIso

theorem mem_relativeFilters (z : μ.samePrice A B) (q : μ.relativeExact A B) :
    q ∈ (μ.relativeFilters A B z).val ↔ z ≤ q.val := Iff.rfl

theorem outerSub_sup_le_add (U V : L) :
    μ.outerSub (U ⊔ V) ≤ μ.outerSub U + μ.outerSub V := by
  change _ ≤ (⨅ u, ⨅ _ : U ≤ openSub u, μ u) + ⨅ v, ⨅ _ : V ≤ openSub v, μ v
  rw [ENNReal.iInf_add]
  refine _root_.le_iInf fun u => ?_
  rw [ENNReal.iInf_add]
  refine _root_.le_iInf fun a => ?_
  simp only [ENNReal.add_iInf]
  refine _root_.le_iInf₂ fun v b => ?_
  exact (μ.outerSub_le_of_le (show U ⊔ V ≤ openSub (u ⊔ v) by
    rw [openSub_sup]
    exact sup_le_sup a b)).trans (μ.map_sup u v)

theorem relativeParts_samePrice (A B : L) :
    RelativeParts μ.nullPieces A B ⊆ μ.samePrice A B := by
  rintro z ⟨h,(n : μ.outerSub (z \ A) = 0)⟩
  refine ⟨h,le_antisymm ?_ (μ.outerSub_mono h.1)⟩
  have k := μ.outerSub_sup_le_add (z \ A) A
  rwa [sdiff_sup_cancel h.1,n,zero_add] at k

/-- If global null traces reconstruct, every interval is reconstructed
by its zero-increment traces. -/
def samePriceIdeals (l : A ≤ B) (e : L ≃o BoundedJoinIdeal μ.nullPieces)
    (r : ∀ z x, x ∈ (e z).val ↔ x.val ≤ z) :
    Set.Icc A B ≃o BoundedJoinIdeal (μ.samePrice A B) :=
  (RelativeParts.family μ.nullPieces_lower A B).enlarge (μ.samePrice_family A B)
    (μ.relativeParts_samePrice A B) (RelativeParts.intervalIso μ.nullPieces_lower l e r)
    (fun _ _ => Iff.rfl)

theorem mem_samePriceIdeals (l : A ≤ B) (e : L ≃o BoundedJoinIdeal μ.nullPieces)
    (r : ∀ z x, x ∈ (e z).val ↔ x.val ≤ z) (z : Set.Icc A B) (p : μ.samePrice A B) :
    p ∈ (μ.samePriceIdeals l e r z).val ↔ p.val ≤ z.val := Iff.rfl

theorem relativeExact_least (l : A ≤ B) :
    (∃ z : μ.relativeExact A B, ∀ w, z ≤ w) ↔ RelativeTests A B := by
  let a : μ.samePrice A B := ⟨A,⟨le_rfl,l⟩,rfl⟩
  refine ⟨?_,fun h => ⟨⟨a,h⟩,fun w => w.val.property.1.1⟩⟩
  rintro ⟨z,n⟩
  have eq : z.val = a := le_antisymm
    ((μ.samePrice_basis A B).determine a z.val (fun w h _ => n ⟨w,h⟩))
    z.val.property.1.1
  have t : RelativeTests z.val.val B := z.property
  rw [eq] at t
  exact t

theorem samePrice_nulls_necessary {ν : SigmaValuation Y}
    (f : μ.samePrice A B ≃o ↥ν.nullPieces) : RelativeTests A B := by
  let z : ν.nullPieces := ⟨⊥,ν.outerSub_bot⟩
  have w := (null_lindelof_iff z).mp isLindelof_sigmaSublocale_dual
  have d : (f.symm z).val = A := by
    have l := (f.symm z).property.1
    let a : μ.samePrice A B := ⟨A,⟨le_rfl,l.1.trans l.2⟩,rfl⟩
    exact le_antisymm (show f.symm z ≤ a from f.symm_apply_le.mpr
      (show (⊥ : SigmaSublocale Y) ≤ (f a).val from bot_le)) l.1
  rw [← d]
  exact (μ.relativeExact_iff _).mpr (w.map f.symm)

end SigmaValuation
end
