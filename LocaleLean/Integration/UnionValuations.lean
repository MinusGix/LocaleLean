/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DirectedUnion
import LocaleLean.Measure.OuterMeasure
import LocaleLean.PullbackSublocale

/-! # Prices on countably directed unions

Coherent families of σ-valuations glue uniquely. The outer price
of a region is the minimum of the prices of its stage images.
The minimum need not occur at the first stage. It persists under
further refinement.
-/

open scoped ENNReal
open SigmaValuation SigmaSublocale
open SigmaCompleteLattice
noncomputable section
namespace SigmaFrame
variable {ι : Type*} [Preorder ι] {X : ι → Type*} [∀ i, SigmaFrame (X i)]
  {Y Z : Type*} [SigmaFrame Y] [SigmaFrame Z]
namespace DirectedUnion
variable (U : DirectedUnion X Y) {i j k : ι}

theorem valuation (f : ∀ i, SigmaValuation (X i))
    (q : U.Compatible (T := ℝ≥0∞) (fun i => f i)) :
    ∃! μ : SigmaValuation Y, ∀ i x, μ (U.inc i x) = f i x := by
  let a := U.glue (T := ℝ≥0∞) (fun i => f i)
  have p (i) (x : X i) : a (U.inc i x) = f i x := U.glue_apply q i x
  obtain ⟨j,_⟩ := U.one ⊥
  have b : a ⊥ = 0 := by rw [← (U.inc j).map_bot,p,(f j).map_bot]
  have m : Monotone a := by
    intro x y l
    obtain ⟨i,u,v,rfl,rfl⟩ := U.pair x y
    rw [p,p]
    exact (f i).mono ((U.order _ _ _).mp l)
  have d (x y) : a x + a y = a (x ⊔ y) + a (x ⊓ y) := by
    obtain ⟨i,u,v,rfl,rfl⟩ := U.pair x y
    rw [← (U.inc i).map_inf,← (U.inc i).map_sup,p,p,p,p,(f i).modular]
  have t (g : ℕ → Y) (l : Monotone g) : a (σSup g) = ⨆ i, a (g i) := by
    obtain ⟨i,w,r⟩ := U.sequence g
    have z : Monotone w := fun i j e => (U.order _ _ _).mp (by rw [r,r]; exact l e)
    rw [← funext r,← (U.inc i).map_σSup,p,(f i).σcontinuous z]
    exact iSup_congr fun n => (p i _).symm
  refine ⟨⟨a,b,m,d,t⟩,p,fun ν e => SigmaValuation.ext ?_⟩
  intro y
  obtain ⟨i,x,rfl⟩ := U.one y
  exact (e i x).trans (p i x).symm

variable {μ : SigmaValuation Y} {f : ∀ i, SigmaValuation (X i)}
  (q : ∀ i x, μ (U.inc i x) = f i x)

theorem image_step (h : i ≤ j) (A : SigmaSublocale Y) :
    directImage (U.step h) (directImage (U.inc j) A) = directImage (U.inc i) A := by
  change directImage ((U.inc j).comp (U.step h)) A = _
  rw [U.inc_comp]

/-- The comparison used for both stage images and the direct limit. -/
theorem le_image_price {D E : Type*} [SigmaFrame D] [SigmaFrame E]
    {ρ : SigmaValuation D} {ν : SigmaValuation E} (g : D →σ E)
    (e : ∀ x, ν (g x) = ρ x) (A : SigmaSublocale E) :
    ν.outerSub A ≤ ρ.outerSub (directImage g A) := by
  apply le_iInf₂
  intro u l
  exact (ν.outerSub_le_of_le ((directImage_le_open_iff _ _ _).mp l)).trans_eq (e u)

include q

theorem price_anti (A : SigmaSublocale Y) :
    Antitone fun i => (f i).outerSub (directImage (U.inc i) A) := by
  intro i j h
  dsimp only
  rw [← U.image_step h]
  exact le_image_price _ (fun x => by rw [← q,← q,U.comm]) _

theorem price_min (A : SigmaSublocale Y) :
    ∃ i, ∀ j, i ≤ j → (f j).outerSub (directImage (U.inc j) A) = μ.outerSub A := by
  let S := {r | ∃ y, A ≤ openSub y ∧ μ y = r}
  have ne : S.Nonempty := ⟨_,⊤,by rw [openSub_top]; exact le_top,rfl⟩
  obtain ⟨_,_,lim,mem⟩ := exists_seq_tendsto_sInf ne (OrderBot.bddBelow S)
  choose y sub eq using mem
  obtain ⟨i,x,p⟩ := U.sequence y
  have le : (f i).outerSub (directImage (U.inc i) A) ≤ sInf S := by
    apply ge_of_tendsto' lim
    intro n
    rw [← eq n,← p n,q]
    exact (f i).outerSub_le_of_le ((directImage_le_open_iff _ _ _).mpr (by rw [p]; exact sub n))
  have b : sInf S ≤ μ.outerSub A := by
    apply le_iInf₂
    exact fun y l => _root_.sInf_le (show μ y ∈ S from ⟨y,l,rfl⟩)
  exact ⟨i,fun j h => le_antisymm ((U.price_anti q A h).trans (le.trans b))
    (le_image_price _ (q j) A)⟩

/-- One stage suffices for countably many regions simultaneously. -/
theorem prices (A : ℕ → SigmaSublocale Y) :
    ∃ i, ∀ j, i ≤ j → ∀ n,
      (f j).outerSub (directImage (U.inc j) (A n)) = μ.outerSub (A n) := by
  choose a k using fun n => U.price_min q (A n)
  obtain ⟨i,l⟩ := U.upper a
  exact ⟨i,fun j h n => k n j ((l n).trans h)⟩

end DirectedUnion
end SigmaFrame
end
