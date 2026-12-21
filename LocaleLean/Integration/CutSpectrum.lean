/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PositiveTestSize
import LocaleLean.Integration.RelativeBounds

/-! # An entire spectrum of cuts, one for each subset of an index set -/

open Cardinal
universe u
namespace Order
variable {L : Type u} [Coframe L] {A B C : L} {κ : Cardinal.{u}} {ι : Type u}
namespace CutFamily
variable (f : CutFamily B ι)

def omitSet (S : Set ι) := (f.reindex (Function.Embedding.subtype (· ∈ S))).rest

theorem omit_eq (S : Set ι) : f.omitSet S = B ⊓ ⨅ i : S, (f.test i.val).compl := rfl

theorem omit_le (S : Set ι) : f.omitSet S ≤ B := inf_le_left

theorem keeps (S : Set ι) (i : ι) : f.piece i ≤ f.omitSet S ↔ i ∉ S := by
  refine ⟨fun k m => f.nonzero i (disjoint_self.mp ?_),fun t =>
    le_inf inf_le_left (le_iInf fun j : S => f.pieces _ _ fun e => t (e ▸ j.property))⟩
  exact (f.test i).isCompl'.disjoint.mono inf_le_right
    ((k.trans inf_le_right).trans (iInf_le _ (⟨i,m⟩ : S)))

theorem omit_compare (S T : Set ι) : f.omitSet T ≤ f.omitSet S ↔ S ⊆ T := by
  refine ⟨fun k i m => Classical.byContradiction fun n =>
    (f.keeps S i).mp (((f.keeps T i).mpr n).trans k) m,fun k =>
      le_inf inf_le_left (le_iInf fun i : S => inf_le_right.trans ?_)⟩
  exact iInf_le _ (⟨_,k i.property⟩ : T)

def powerset : Set ι ↪o Set.Iic B :=
  OrderEmbedding.ofMapLEIff (fun S => ⟨_,f.omit_le Sᶜ⟩)
    (fun _ _ => (f.omit_compare _ _).trans compl_le_compl_iff_le)

theorem omit_rest (S : Set ι) : f.rest ≤ f.omitSet S :=
  le_inf inf_le_left (le_iInf fun i : S => f.misses i.val)

theorem contained (S : Set ι) (T : L) (r : f.rest ≤ T) :
    f.omitSet S ≤ T ↔ ∀ i ∉ S, f.piece i ≤ T := by
  refine ⟨fun l i n => ((f.keeps _ _).mpr n).trans l,fun h => ?_⟩
  let x : Set.Icc f.rest B := ⟨_,f.omit_rest S,f.omit_le S⟩
  let y : Set.Icc f.rest B := ⟨_,le_inf r f.rest_le,inf_le_right⟩
  have l : x ≤ y := by
    apply (f.compare _ _).mp
    intro i
    by_cases t : i ∈ S
    · have e : Disjoint x.val (f.test i).elt :=
        (f.test i).isCompl'.symm.disjoint.mono_left
          (inf_le_right.trans (iInf_le _ (⟨_,t⟩ : S)))
      exact e.le_bot.trans bot_le
    exact le_inf (le_inf ((inf_le_inf_right _ x.property.2).trans (h i t))
      (inf_le_left.trans x.property.2)) inf_le_right
  exact (show x.val ≤ T ⊓ B from l).trans inf_le_left

variable {X : Type u} [SigmaFrame X] {Y : SigmaSublocale X} (d : CutFamily Y ι)

theorem absolute_bound (y : Y.IsGDelta) (a : ℵ₀ ≤ κ) :
    MeetBound κ d.rest ↔ #ι ≤ κ := by
  have h := (MeetBound.countable.mpr (HasCountableMeetWitness.of_dual y.dual_lindelof)).mono a
  exact ⟨fun k => (d.interval_bound a).mp (k.interval d.rest_le),
    fun k => h.trans ((d.interval_bound a).mpr k) a⟩

end CutFamily
end Order
