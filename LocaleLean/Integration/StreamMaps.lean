/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StreamContinuity
import LocaleLean.Integration.CoinActions

/-! # All coframe endomorphisms and all σ-locale endomorphisms of random coins

The classical criterion for a coframe map is admissibility alone.
For a σ-locale map it is ordinary nonsingularity and continuity on
one conull Gδ domain. Neither assertion assumes invertibility.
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

open SigmaCompleteLattice
variable {f g : Ω → Ω} {F H : L → L}

theorem Pulls.admissible (h : Pulls f F) : Admissible f := by
  refine ⟨h.tendsto,fun u => ?_⟩
  obtain ⟨t,eq,_⟩ := h.opens u
  exact ⟨_,t.gdelta,eq⟩

namespace Admissible
variable (h : Admissible f)

def test (h : Admissible f) (u : X) : L :=
  (h.pull ⟨_,gdelta_of_complemented random_fitted ⟨_,openSub_isCompl_closedSub u⟩⟩).val

def negative (h : Admissible f) (u : X) : L :=
  (h.pull ⟨_,gdelta_of_complemented random_fitted ⟨_,closedSub_isCompl_openSub u⟩⟩).val

theorem test_rep {u : X} {A : Set Ω} (r : Rep A (openSub u)) :
    Rep (f ⁻¹' A) (h.test u) :=
  h.pull_rep ⟨_,gdelta_of_complemented random_fitted ⟨_,openSub_isCompl_closedSub u⟩⟩ r

theorem negative_rep {u : X} {A : Set Ω} (r : Rep A (closedSub u)) :
    Rep (f ⁻¹' A) (h.negative u) :=
  h.pull_rep ⟨_,gdelta_of_complemented random_fitted ⟨_,closedSub_isCompl_openSub u⟩⟩ r

theorem pair (u : X) : IsCompl (h.test u) (h.negative u) := by
  obtain ⟨v,rfl⟩ := randomMap_surjective u
  have a := h.test_rep (Rep.basic v)
  have b := h.negative_rep ((Rep.basic v).compl (openSub_isCompl_closedSub _))
  exact IsCompl.of_eq (((a.inter b).eq_iff Rep.empty).mpr
    (EventuallyEqSet.of_eq (by simp))) (((a.union b).eq_iff Rep.univ).mpr
      (EventuallyEqSet.of_eq (by simp)))

theorem meets (u : ℕ → X) : h.negative (σSup u) = ⨅ i, h.negative (u i) := by
  have choose (i : ℕ) := Rep.exists_set (gdelta_of_complemented random_fitted
    ⟨_,closedSub_isCompl_openSub (u i)⟩)
  choose A r using choose
  have a := Rep.iInter r
  have eq : (⨅ i, closedSub (u i)) = closedSub (σSup u) :=
    le_antisymm (le_closedSub_σSup _ _ fun i => _root_.iInf_le _ i)
      (_root_.le_iInf (closedSub_σSup_le _))
  rw [eq] at a
  have b := Rep.iInter (fun i => h.negative_rep (r i))
  exact ((h.negative_rep a).eq_iff b).mpr (EventuallyEqSet.of_eq Set.preimage_iInter)

theorem laws : Observable.LocalLaws h.test where
  bot := ((h.test_rep (u := ⊥) (by rw [openSub_bot]; exact Rep.empty)).eq_iff Rep.empty).mpr .rfl
  top := ((h.test_rep (u := ⊤) (by rw [openSub_top]; exact Rep.univ)).eq_iff Rep.univ).mpr .rfl
  inf u v := by
    obtain ⟨a,rfl⟩ := randomMap_surjective u
    obtain ⟨b,rfl⟩ := randomMap_surjective v
    have both := (Rep.basic a).inter (Rep.basic b)
    rw [← openSub_inf] at both
    exact ((h.test_rep both).eq_iff
      ((h.test_rep (Rep.basic a)).inter (h.test_rep (Rep.basic b)))).mpr .rfl
  join z u := Order.local_join_of_complements (h.pair _) (fun i => h.pair (u i)) (h.meets u) z

def inverseImage (h : Admissible f) : L → L := Observable.LocalLaws.envelope h.test

theorem pulls : Pulls f h.inverseImage := by
  refine ⟨h.laws.coframe random_fitted,fun i => ?_⟩
  rw [inverseImage,h.laws.on_open random_fitted]
  exact h.test_rep (Represents.identity i)

end Admissible

theorem admissible_iff (f : Ω → Ω) : Admissible f ↔ ∃! F : L → L, Pulls f F := by
  constructor
  · intro h
    exact ⟨_,h.pulls,fun _ k => (k.eq_iff h.pulls).mpr .rfl⟩
  rintro ⟨_,h,_⟩
  exact h.admissible

theorem Admissible.nonsingular (h : Admissible f) : Tendsto f (ae m) (ae m) :=
  h.pulls.tendsto_ae

/-- Classical criterion for a stream function to induce a locale map.
Changing it outside a conull Gδ is harmless. -/
theorem locale_map_iff (f : Ω → Ω) :
    ContinuousOffSmall f ∧ Tendsto f (ae m) (ae m) ↔
      ∃! a : X →σ X, Pulls f (pullback a) := by
  constructor
  · rintro ⟨c,n⟩
    have h := (c.admissible n).pulls
    obtain ⟨a,eq,_⟩ := (pullback_iff_opens h.coframe).mpr (h.opens_iff.mpr c)
    exact ⟨a,by change Pulls f (pullback a); rwa [eq],fun _ k => pullback_injective
      (((k.eq_iff h).mpr .rfl).trans eq.symm)⟩
  rintro ⟨a,h,_⟩
  exact ⟨h.opens_iff.mp (fun _ => ⟨_,(pullback_openSub a _).symm⟩),h.tendsto_ae⟩

/-- Exact null exceptions determine even the a.e. stream function. -/
theorem Pulls.eq_on_exact_iff (h : Pulls f F) (k : Pulls g H) :
    (∀ q : (μ).exactPieces, F q.val.val = H q.val.val) ↔ f =ᵐ[m] g := by
  rw [← h.eq_ae_iff k]
  exact ⟨h.coframe.ext_exact random_fitted cheapCovers random_basis k.coframe,
    fun eq _ => congrFun eq _⟩

end
end CantorSpace.ClosedNull
