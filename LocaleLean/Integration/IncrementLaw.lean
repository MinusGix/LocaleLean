/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IntervalIncrements
import LocaleLean.Integration.SliceLogic

/-! # Realizing an interval with its numerical increments

When the region map comes from an observable map, old open covers
suffice to recover the price of every region of the interval.
The resulting law has approximate complements on the new logic.
-/

open Order SigmaCompleteLattice SigmaSublocale
open scoped ENNReal
noncomputable section
namespace SigmaValuation
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : SigmaValuation X}
  {A B : SigmaSublocale X} {b : X →σ Y}
local notation "L" => SigmaSublocale X
local notation "K" => SigmaSublocale Y
variable (l : A ≤ B) (k : IntervalComparison A B (pullback b))
  (o : Function.Surjective (pullback b))

namespace ModularInterval
variable (h : μ.ModularInterval A B)

def law (h : μ.ModularInterval A B) (l : A ≤ B)
    (k : IntervalComparison A B (pullback b)) (o : Function.Surjective (pullback b)) :
    SigmaValuation Y :=
  (h.increment (k.iso l o)).onOpens

theorem law_open (u : X) :
    h.law l k o (b u) = μ.outerSub (A ⊔ openSub u ⊓ B) - μ.outerSub A := by
  let x := intervalProjection l (openSub u)
  have p : k.iso l o x = openSub (b u) :=
    (k.fixed l _).trans (pullback_openSub _ _)
  change h.increment (k.iso l o) (openSub (b u)) = _
  rw [← p,h.increment_apply]
  rfl

theorem law_open_le (u : X) : h.law l k o (b u) ≤ μ u := by
  rw [h.law_open,tsub_le_iff_left]
  have v := μ.outerSub_sup_le_add A (openSub u)
  rw [μ.outerSub_openSub] at v
  exact (μ.outerSub_mono (sup_le_sup le_rfl inf_le_left)).trans v

theorem law_price (x : Set.Icc A B) :
    (h.law l k o).outerSub (pullback b x.val) = μ.outerSub x.val - μ.outerSub A := by
  refine le_antisymm ?_ (_root_.le_iInf₂ fun v m => ?_)
  · by_cases f : μ.outerSub A = ∞
    · have c := h.law_open l k o ⊤
      rw [b.map_top,f,ENNReal.sub_top] at c
      rw [f,ENNReal.sub_top]
      exact ((h.law l k o).outerSub_le_top _).trans c.le
    apply ENNReal.le_sub_of_add_le_left f
    apply _root_.le_iInf₂
    intro u a
    have t : pullback b x.val ≤ openSub (b u) := by
      rw [← pullback_openSub]
      exact pullback_mono b a
    apply le_trans (add_le_add le_rfl ((h.law l k o).outerSub_le_of_le t))
    rw [h.law_open,add_tsub_cancel_of_le (μ.outerSub_mono le_sup_left)]
    exact μ.outerSub_le_of_le (sup_le (x.property.1.trans a) inf_le_left)
  rw [← h.increment_apply (k.iso l o) x]
  exact (h.increment (k.iso l o)).mono m

theorem law_region (z : K) :
    (h.law l k o).outerSub z = h.increment (k.iso l o) z := by
  obtain ⟨x,rfl⟩ := (k.iso l o).surjective z
  rw [h.increment_apply,k.iso_apply,h.law_price]

theorem law_approximate : (h.law l k o).ApproximateComplements :=
  (approximate_iff_valuation _).mpr ⟨_,fun z => (h.law_region l k o z).symm⟩

theorem law_total :
    h.law l k o ⊤ = μ.outerSub B - μ.outerSub A := by
  have p := h.law_open l k o ⊤
  rwa [b.map_top,openSub_top,top_inf_eq,sup_eq_right.mpr l] at p

theorem law_finite [μ.IsFiniteValuation] : (h.law l k o).IsFiniteValuation := by
  refine ⟨?_⟩
  rw [h.law_total]
  exact ne_top_of_le_ne_top (μ.measure_ne_top _) (tsub_le_self.trans (μ.outerSub_le_top _))

theorem law_sigmaFinite [μ.IsSigmaFiniteValuation] : (h.law l k o).IsSigmaFiniteValuation := by
  obtain ⟨u,m,t,f⟩ := IsSigmaFiniteValuation.exists_cover (μ := μ)
  refine ⟨fun i => b (u i),b.monotone.comp m,?_,fun i =>
    ne_top_of_le_ne_top (f i) (h.law_open_le l k o _)⟩
  rw [← b.map_σSup,t,b.map_top]

end ModularInterval

include l k o in
theorem modularInterval_iff_law (μ : SigmaValuation X) :
    μ.ModularInterval A B ↔
      ∃! ν : SigmaValuation Y, ν.ApproximateComplements ∧ ∀ x : Set.Icc A B,
        ν.outerSub (pullback b x.val) = μ.outerSub x.val - μ.outerSub A := by
  constructor
  · intro h
    refine ⟨h.law l k o,⟨h.law_approximate l k o,h.law_price l k o⟩,
      fun ν c => SigmaValuation.ext fun v => ?_⟩
    obtain ⟨x,p⟩ := (k.iso l o).surjective (openSub v)
    rw [k.iso_apply] at p
    rw [← ν.outerSub_openSub,← (h.law l k o).outerSub_openSub,← p,c.2,h.law_price]
  rintro ⟨ν,⟨v,d⟩,_⟩
  apply (modularInterval_iff_increment μ (k.iso l o)).mpr
  refine ⟨v.extension,d,fun ρ g => SigmaValuation.ext fun z => ?_⟩
  obtain ⟨x,rfl⟩ := (k.iso l o).surjective z
  rw [g,k.iso_apply,v.extension_apply,d]

end SigmaValuation
end
