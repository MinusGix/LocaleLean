/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LaterComparison
import LocaleLean.Congruence.Frame

/-! # Pullback prices are eventually attained in the stages

No finiteness, faithfulness, fittedness or equality under pullback
at the individual steps is assumed.
-/

open scoped ENNReal
open SigmaValuation
open SigmaSublocale
open SigmaCompleteLattice
noncomputable section
namespace SigmaFrame
variable {ι : Type*} [Preorder ι] {X : ι → Type*} [∀ i, SigmaFrame (X i)]
  {Y Z : Type*} [SigmaFrame Y] [SigmaFrame Z]
namespace DirectedUnion
variable (U : DirectedUnion X Y) {i j k : ι}

/-- Preservation on opens gives the upper bound under pullback. -/
theorem pullback_price_le {D E : Type*} [SigmaFrame D] [SigmaFrame E]
    {ρ : SigmaValuation D} {ν : SigmaValuation E} (g : D →σ E)
    (e : ∀ x, ν (g x) = ρ x) (A : SigmaSublocale D) :
    ν.outerSub (pullback g A) ≤ ρ.outerSub A :=
  (le_image_price g e _).trans (ρ.outerSub_mono ((gc_directImage_pullback g).l_u_le A))

variable {μ : SigmaValuation Y} {f : ∀ i, SigmaValuation (X i)}
  (q : ∀ i x, μ (U.inc i x) = f i x)
include q

theorem step_price (h : i ≤ j) (x : X i) : f j (U.step h x) = f i x := by
  rw [← q,U.comm,q]

theorem pull_price_anti (h : i ≤ j) (l : j ≤ k) (A : SigmaSublocale (X i)) :
    (f k).outerSub (pullback (U.step (h.trans l)) A) ≤ (f j).outerSub (pullback (U.step h) A) :=
  by
    rw [← U.step_pull h l]
    exact pullback_price_le _ (U.step_price q l) _

theorem pull_price_glb (A : SigmaSublocale (X i)) (r : ℝ≥0∞) :
    r ≤ μ.outerSub (pullback (U.inc i) A) ↔
      ∀ j (h : i ≤ j), r ≤ (f j).outerSub (pullback (U.step h) A) := by
  constructor
  · intro g j h
    rw [← U.inc_pullback h] at g
    exact g.trans (pullback_price_le _ (q j) _)
  intro g
  apply le_iInf₂
  intro v l
  change pullback (U.inc i) A ≤ openSub v at l
  obtain ⟨j,x,rfl⟩ := U.one v
  rw [← pullback_openSub] at l
  have b := Frame.IsLindelofElem.of_isCompl_of_isLindelof
    (openSub_isCompl_closedSub x).dual isLindelof_sigmaSublocale_dual
  obtain ⟨k,h,t,e⟩ := (U.later_le b).mp l
  rw [pullback_openSub] at e
  exact (g k h).trans (((f k).outerSub_le_of_le e).trans_eq
    ((U.step_price q t x).trans (q _ _).symm))

theorem pull_price_min (A : SigmaSublocale (X i)) :
    ∃ j, ∃ h : i ≤ j, ∀ k, ∀ l : j ≤ k,
      (f k).outerSub (pullback (U.step (h.trans l)) A) = μ.outerSub (pullback (U.inc i) A) := by
  let S := {r | ∃ j, ∃ h : i ≤ j, (f j).outerSub (pullback (U.step h) A) = r}
  have ne : S.Nonempty := ⟨_,i,le_rfl,rfl⟩
  obtain ⟨_,_,lim,mem⟩ := exists_seq_tendsto_sInf ne (OrderBot.bddBelow S)
  choose a p e using mem
  obtain ⟨j,b⟩ := U.upper a
  refine ⟨j,(p 0).trans (b 0),fun k l => le_antisymm (le_trans (b := sInf S) ?_ ?_)
    ((U.pull_price_glb q A _).mp le_rfl k _)⟩
  · change _ ≤ sInf S
    apply ge_of_tendsto' lim
    intro n
    rw [← e n]
    exact U.pull_price_anti q (p n) ((b n).trans l) A
  exact (U.pull_price_glb q A _).mpr fun z h =>
    _root_.sInf_le (show _ ∈ S from ⟨z,h,rfl⟩)

theorem pull_price_of_steps (e : ∀ i j (h : i ≤ j) (A : SigmaSublocale (X i)),
    (f j).outerSub (pullback (U.step h) A) = (f i).outerSub A)
    (i : ι) (A : SigmaSublocale (X i)) :
    μ.outerSub (pullback (U.inc i) A) = (f i).outerSub A :=
  le_antisymm (pullback_price_le _ (q i) A)
    ((U.pull_price_glb q A _).mpr fun j h => (e i j h A).ge)

end DirectedUnion
end SigmaFrame
end
