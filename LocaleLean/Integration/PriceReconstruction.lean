/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LikelihoodSpectrum

/-! # Direct recovery of observable opens from two prices

With a separating continuous likelihood ratio, disjoint spectra on
the two sides of a complemented partition recognize exactly the
ordinary clopens. Countable joins give precisely the random opens.
The formula works in the bounded-join ideal completion of the null order
and reads prices only on complemented elements.
-/

namespace Order.Likelihood
open scoped ENNReal

/-- For an arbitrary region one must look outwards at its complemented
neighborhoods. Even nonempty null regions retain a nonempty spectrum. -/
def values {K : Type*} [CompleteLattice K] (p q : K → ℝ≥0∞) (Z : K) : Set ℝ≥0∞ :=
  {t | ∀ A, Z ≤ A → IsComplemented A → t ∈ spectrum p q A}

theorem values_map {L K : Type*} [CompleteLattice L] [CompleteLattice K]
    {p q : L → ℝ≥0∞} {r s : K → ℝ≥0∞} (e : L ≃o K)
    (h : ∀ B, IsComplemented B → p B = r (e B))
    (k : ∀ B, IsComplemented B → q B = s (e B)) (Z : L) :
    values p q Z = values r s (e Z) := by
  ext t
  constructor
  · rintro mem B le ⟨C,c⟩
    obtain ⟨A,rfl⟩ := e.surjective B
    obtain ⟨D,rfl⟩ := e.surjective C
    rw [← spectrum_map e h k A]
    exact mem _ (e.le_iff_le.mp le) ⟨_,e.isCompl_iff.mpr c⟩
  rintro mem B le ⟨C,c⟩
  rw [spectrum_map e h k B]
  exact mem _ (e.monotone le) ⟨_,e.isCompl_iff.mp c⟩

end Order.Likelihood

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
open Order.Likelihood SigmaCompleteLattice
local notation "J" => Order.BoundedJoinIdeal Piece

theorem support_hull (Z : L) :
    ∃ A, Z ≤ A ∧ IsComplemented A ∧ support A = support Z := by
  let u := randomMap (outside Z)
  have le := (openSub_isCompl_closedSub u).le_right_iff.mpr (outside_disjoint Z)
  refine ⟨_,le,⟨_,closedSub_isCompl_openSub u⟩,Set.Subset.antisymm ?_ (support_mono le)⟩
  intro x hx
  by_contra bad
  exact hx (outside Z) bad (closedSub_isCompl_openSub u).inf_eq_bot

theorem support_full_iff (Z : L) : support Z = Set.univ ↔ IsDense Z := by
  constructor
  · intro full a eq
    obtain ⟨u,rfl⟩ := randomMap_surjective a
    have z := ((openSub_isCompl_closedSub _).le_right_iff.mp
      ((le_closedSub_iff_rel_bot Z _).mpr (Z.symm eq))).eq_bot
    have empty : u = ⊥ := by
      apply bot_unique
      intro x hx
      exact absurd z ((show x ∈ support Z by rw [full]; trivial) u hx)
    rw [empty,randomMap.map_bot]
  intro dense
  apply Set.eq_univ_of_forall
  intro x u mem z
  have a := (openSub_isCompl_closedSub _).le_right_iff.mpr (disjoint_iff.mpr z)
  have e := dense _ (Z.symm ((le_closedSub_iff_rel_bot _ _).mp a))
  have bot := full_support (by rw [e,openSub_bot] : openSub (randomMap u) = ⊥)
  rw [bot] at mem
  exact mem

variable {ν η : SigmaValuation X} [IsFiniteValuation ν] [IsFiniteValuation η]
  {w : Ω → ℝ≥0∞} (faith : Random.IsFaithful ν)

/-- The support formula holds even for a region without nonempty Gδ parts. -/
theorem ContinuousRatio.values_eq (h : ContinuousRatio ν η w)
    (faith : Random.IsFaithful ν) (Z : L) :
    values ν.outerSub η.outerSub Z = w '' support Z := by
  ext t
  constructor
  · intro mem
    obtain ⟨A,le,c,eq⟩ := support_hull Z
    rw [← eq,← h.spectrum_eq faith c]
    exact mem _ le c
  intro mem A le c
  rw [h.spectrum_eq faith c]
  exact Set.image_mono (support_mono le) mem

namespace SeparatingRatio
variable (h : SeparatingRatio ν η w)
include faith h

theorem dense_iff (Z : L) :
    IsDense Z ↔ values ν.outerSub η.outerSub Z = values ν.outerSub η.outerSub ⊤ := by
  have top : support ⊤ = Set.univ := (support_full_iff _).mpr (fun a eq =>
    (show (⊥ : X) = a from eq).symm)
  rw [← support_full_iff,h.values_eq faith,h.values_eq faith,top]
  exact (Set.image_injective.mpr h.inj).eq_iff.symm

theorem split_iff_clopen (Z : L) :
    Split ν.outerSub η.outerSub Z ↔ OrdinaryClopen Z := by
  rw [h.split_iff faith]
  constructor
  · rintro ⟨_,c,d⟩
    exact (ordinary_clopen_iff c).mpr ((Set.disjoint_image_iff h.inj).mp d)
  intro cl
  obtain ⟨u,closed,eq⟩ := cl
  have c : IsCompl Z (closedSub (randomMap u)) := eq.symm ▸ openSub_isCompl_closedSub _
  exact ⟨_,c,Set.disjoint_image_of_injective h.inj ((ordinary_clopen_iff c).mp ⟨u,closed,eq⟩)⟩

/-- The original observable family, as a predicate on regions. -/
theorem observable_iff (Z : L) :
    Order.Likelihood.Observable ν.outerSub η.outerSub Z ↔ Z ∈ Set.range openSub := by
  constructor
  · rintro ⟨f,t,rfl⟩
    choose u _ eq using fun i => (h.split_iff_clopen faith _).mp (t i)
    refine ⟨σSup (fun i => randomMap (u i)),?_⟩
    rw [openSub_σSup,SigmaSublocale.iSup_eq_sSup]
    simp_rw [eq]
    rfl
  rintro ⟨u,rfl⟩
  obtain ⟨v,rfl⟩ := randomMap_surjective u
  obtain ⟨C,rfl⟩ := cantor_clopen_cover v
  refine ⟨fun i => openSub (randomMap (C i).elt),
    fun i => (h.split_iff_clopen faith _).mpr ⟨_,closed_elt (C i),rfl⟩,?_⟩
  rw [randomMap.map_σSup,openSub_σSup,SigmaSublocale.iSup_eq_sSup]
  rfl

/-- Same test on an abstract completion. Values on uncomplemented
ideals may be filled in arbitrarily. -/
theorem recovered {p q : J → ℝ≥0∞}
    (a : ∀ Z, IsComplemented Z → ν.outerSub Z = p (reconstruction Z))
    (b : ∀ Z, IsComplemented Z → η.outerSub Z = q (reconstruction Z)) (I : J) :
    Order.Likelihood.Observable p q I ↔ I ∈ Set.range observed := by
  obtain ⟨Z,rfl⟩ := reconstruction.surjective I
  rw [← observable_map reconstruction a b,h.observable_iff faith]
  exact ⟨fun ⟨u,eq⟩ => ⟨u,congrArg reconstruction eq⟩,
    fun ⟨u,eq⟩ => ⟨u,reconstruction.injective eq⟩⟩

end SeparatingRatio
end
end CantorSpace.ClosedNull
