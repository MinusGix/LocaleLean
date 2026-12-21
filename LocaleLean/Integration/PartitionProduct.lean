/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ClosedPartition

/-! # Taking the product along a disjoint covering by complemented regions

The projections are precisely pullback along each quotient.
The proof only uses the join formula for the given partition.
-/

open LocaleLean.Integration Order SigmaValuation SigmaCompleteLattice
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X
local notation "B" => Clopen (SigmaSublocale X)
variable {μ : SigmaValuation X} [IsFiniteValuation μ]
  {F : SigmaSublocale Y → SigmaSublocale X} {A D : SigmaSublocale X}
variable {ι : Type*} {s : ι → SigmaSublocale X}

structure RegionPartition (s : ι → L) : Prop where
  complemented : ∀ i, IsComplemented (s i)
  disjoint : Pairwise (fun i j => Disjoint (s i) (s j))
  join : ∀ Z, Z = ⨆ i, Z ⊓ s i

theorem ClosedPartition.regions {u : ℕ → X} (h : ClosedPartition u) :
    RegionPartition (fun i => closedSub (u i)) :=
  ⟨fun i => ⟨_,closedSub_isCompl_openSub (u i)⟩,h.disjoint,h.join⟩

namespace RegionPartition
variable (h : RegionPartition s)

def project (s : ι → L) (i : ι) := pullback (Quotient.mkHom (s i))

def assemble (s : ι → L) (g : ∀ i, SigmaSublocale (s i).Quotient) : L :=
  ⨆ i, comap (s i) (g i)

include h

theorem comparison {U V : L} : U ≤ V ↔ ∀ i, project s i U ≤ project s i V := by
  refine ⟨fun l i => pullback_mono _ l,fun m => ?_⟩
  rw [h.join U]
  refine _root_.iSup_le fun i => ?_
  have e := comap_mono (s i) (m i)
  rw [project,comap_pullback,comap_pullback] at e
  exact e.trans inf_le_left

theorem ext {U V : L} (e : ∀ i, project s i U = project s i V) : U = V :=
  le_antisymm (h.comparison.mpr fun i => (e i).le) (h.comparison.mpr fun i => (e i).ge)

theorem assemble_project (Z : L) : assemble s (fun i => project s i Z) = Z := by
  unfold assemble project
  simp only [comap_pullback]
  exact (h.join Z).symm

theorem project_assemble (g : ∀ i, SigmaSublocale (s i).Quotient) (i : ι) :
    project s i (assemble s g) = g i := by
  refine le_antisymm ((comap_le_comap_iff _ _ _).mp ?_) ?_
  · rw [project,comap_pullback]
    obtain ⟨b,c⟩ := h.complemented i
    have l : assemble s g ≤ comap (s i) (g i) ⊔ b := by
      refine _root_.iSup_le fun j => ?_
      by_cases r : j = i
      · subst j
        exact le_sup_left
      exact ((comap_le _ _).trans (c.le_right_iff.mpr (h.disjoint r))).trans le_sup_right
    refine (inf_le_inf_right _ l).trans ?_
    rw [inf_sup_right,c.symm.inf_eq_bot,sup_bot_eq]
    exact inf_le_left
  apply (gc_directImage_pullback (Quotient.mkHom (s i)) _ _).mp
  exact _root_.le_iSup (fun j => comap (s j) (g j)) i

/-- Product decomposition of all regions. -/
def product : L ≃o (∀ i, SigmaSublocale (s i).Quotient) where
  toFun Z i := project s i Z
  invFun := assemble s
  left_inv := h.assemble_project
  right_inv := fun g => funext (h.project_assemble g)
  map_rel_iff' := h.comparison.symm

theorem coframe_iff : IsCoframeMap F ↔ ∀ i, IsCoframeMap (project s i ∘ F) := by
  refine ⟨fun k i => k.comp (coframe_pullback _),fun k => ?_⟩
  constructor
  · exact h.ext (fun i => (k i).map_bot.trans (coframe_pullback _).map_bot.symm)
  · intro a b
    exact h.ext (fun i => ((k i).map_sup _ _).trans ((coframe_pullback _).map_sup _ _).symm)
  intro T
  apply h.ext
  intro i
  rw [project,(coframe_pullback _).map_sInf,Set.image_image]
  exact (k i).map_sInf T

end RegionPartition
end SigmaSublocale
end
