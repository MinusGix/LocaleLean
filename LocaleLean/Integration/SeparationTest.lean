/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DiscretePartitions

/-! # Existence and uniqueness for the discrete test object

No hypotheses on the σ-frame are needed. Testing uniqueness on just
two outputs forces probabilities to separate the opens. Countably many
outputs then test the precise extra condition for existence.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

open LocaleLean.Integration Order TopologicalSpace SpatialRegions
namespace ProbabilityLaw
open FiniteLaw
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "D" => Opens ℕ

/-- Existence and uniqueness for all maps satisfying the three face conditions. -/
def RepresentsMarked (X Y : Type*) [SigmaFrame X] [SigmaFrame Y] : Prop :=
  ∀ F : ProbabilityLaw X → ProbabilityLaw Y,
    PullsFaces mix mix (markedFaces X) (markedFaces Y) F →
      ∃! G : SigmaSublocale Y → SigmaSublocale X, ∃ k : IsCoframeMap G, transport k = F

namespace Binary
variable (c : Clopen (SigmaSublocale X))
open Classical in
def select (A : SigmaSublocale D) : SigmaSublocale X :=
  (if atom 0 ≤ A then ⊤ else c.compl) ⊓ (if atom 1 ≤ A then ⊤ else c.elt)

theorem read : select c (SigmaSublocale.openSub (Band.digit 0)) = c.elt := by
  have a : atom 0 ≤ SigmaSublocale.openSub (Band.digit 0) := mem_open.mpr rfl
  have b : ¬ atom 1 ≤ SigmaSublocale.openSub (Band.digit 0) := by
    rw [mem_open]
    exact one_ne_zero
  simp [select,a,b]

theorem le_select (Z : SigmaSublocale X) (A : SigmaSublocale D) :
    Z ≤ select c A ↔ (¬ Z ≤ c.compl → atom 0 ≤ A) ∧ (¬ Z ≤ c.elt → atom 1 ≤ A) := by
  unfold select
  rw [le_inf_iff]
  constructor
  · rintro ⟨l,r⟩
    exact ⟨fun k => by_contra fun n => k (by simpa only [ite_eq_right n] using l),
      fun k => by_contra fun n => k (by simpa only [ite_eq_right n] using r)⟩
  rintro ⟨a,b⟩
  constructor
  · split
    · exact le_top
    next h => exact not_not.mp (mt a h)
  split
  · exact le_top
  next h => exact not_not.mp (mt b h)

theorem coframe : IsCoframeMap (select c) where
  map_bot := by
    simp only [select,le_bot_iff,(minimal (α := ℕ) _).ne_bot,ite_false,
      c.isCompl'.symm.inf_eq_bot]
  map_sup U V := by
    rw [select,atom_or (minimal 0),atom_or (minimal 1),select,select]
    by_cases a : atom 0 ≤ U <;> by_cases b : atom 0 ≤ V <;>
      by_cases g : atom 1 ≤ U <;> by_cases h : atom 1 ≤ V <;>
      simp [a,b,g,h,c.isCompl'.symm.inf_eq_bot,c.isCompl'.sup_eq_top,
        c.isCompl'.symm.sup_eq_top]
  map_sInf S := by
    apply eq_of_forall_le_iff
    intro Z
    simp only [le_select,le_sInf_iff,Set.forall_mem_image]
    exact ⟨fun h _ m => ⟨fun k => h.1 k _ m,fun k => h.2 k _ m⟩,
      fun h => ⟨fun k _ m => (h m).1 k,fun k _ m => (h m).2 k⟩⟩

theorem same {c d : Clopen (SigmaSublocale X)} (h : Band.mark X c = Band.mark X d) :
    transport (coframe c) = transport (coframe d) := by
  rw [transport_eq_push,transport_eq_push]
  apply congrArg pushBands
  apply Band.complete_ext
  intro x
  rw [Band.observation_apply,bandMap_region,bandMap_region]
  have e : Band.ofRegion c.compl = Band.ofRegion d.compl := by
    change Band.mark X cᶜ = Band.mark X dᶜ
    rw [map_compl',map_compl',h]
  have g : Band.ofRegion c.elt = Band.ofRegion d.elt := h
  simp only [select,Band.region_inf]
  split_ifs <;> simp only [e,g]

end Binary

theorem separated_of_unique (k : RepresentsMarked X D) : Band.Separates X := by
  apply Band.separates_iff_mark.mpr
  intro c d h
  have eq := (k _ (transport_faces (Binary.coframe d))).unique
    (y₁ := Binary.select c) (y₂ := Binary.select d)
    ⟨Binary.coframe c,Binary.same h⟩ ⟨Binary.coframe d,rfl⟩
  exact Clopen.ext ((Binary.read c).symm.trans
    ((congrFun eq _).trans (Binary.read d)))

/-- The exact test with no hypotheses on the logic. -/
theorem represents_discrete_iff :
    RepresentsMarked X D ↔ Band.Separates X ∧ Band.ReflectsPartitions X := by
  refine ⟨fun k => ⟨separated_of_unique k,?_⟩,fun h _ a =>
    (pulls_iff_transport_of_reflection h.1 h.2).mp a⟩
  exact (reflects_iff_discrete (separated_of_unique k)).mpr fun F m => (k F m).exists

theorem represents_of_discrete (k : RepresentsMarked X D) : RepresentsMarked X Y := by
  obtain ⟨a,b⟩ := represents_discrete_iff.mp k
  exact fun _ t => (pulls_iff_transport_of_reflection a b).mp t

theorem represents_iff_sound (u : UniversalExtension X) :
    RepresentsMarked X D ↔ Band.Separates X ∧ PartitionSound (SigmaSublocale X) := by
  rw [represents_discrete_iff,Band.reflects_iff u]

end ProbabilityLaw
end
