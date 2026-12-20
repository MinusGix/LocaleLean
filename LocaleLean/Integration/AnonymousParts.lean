/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AdditiveBounds
import LocaleLean.Integration.UniformAC

/-! # Recognizing the parts of a named reference using just addition

The zero tests on summands recognize its carrier congruence. Thus
the greatest summand carried by a region can be found before knowing
any numerical value. The same procedure works below every finite law.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace NullMixtures
variable {D X : Type*} [SigmaFrame X] (a : D → D → D) (Z : X → Set D)

def summand (p q : D) := ∃ r, a p r = q

def lives (p : D) (A : SigmaSublocale X) :=
  ∀ q, summand a q p → ∀ x y, A.rel x y → (q ∈ Z x ↔ q ∈ Z y)

def partOf (p : D) (A : SigmaSublocale X) (q : D) :=
  summand a q p ∧ lives a Z q A ∧
    ∀ r, summand a r p → lives a Z r A → summand a r q

end NullMixtures

namespace SigmaValuation
variable {L : Type*} [SigmaCompleteLattice L] {p q : SigmaValuation L}

theorem le_of_summand (k : summand plus p q) (x : L) : p x ≤ q x := by
  obtain ⟨r,rfl⟩ := k
  exact le_self_add

theorem finite_of_summand [q.IsFiniteValuation] (k : summand plus p q) :
    p.IsFiniteValuation := ⟨ne_top_of_le_ne_top (q.measure_ne_top _) (le_of_summand k _)⟩

namespace FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ ν : FiniteLaw X}
  {A : SigmaSublocale X} {w : SigmaValuation X}

theorem summand_iff : summand plus ν.val μ.val ↔ ν ≤ μ := by
  constructor
  · rintro ⟨r,e⟩
    have t : summand plus r μ.val :=
      ⟨ν.val,(SigmaValuation.ext fun _ => add_comm _ _).trans e⟩
    exact le_iff_exists.mpr ⟨⟨r,finite_of_summand t⟩,ext fun x => DFunLike.congr_fun e x⟩
  intro l
  obtain ⟨t,rfl⟩ := le_iff_exists.mp l
  exact ⟨t.val,rfl⟩

theorem lives_iff : lives plus atZero μ.val A ↔ μ.carrier ≤ A := by
  constructor
  · intro k
    apply carrier_le.mpr
    have test (x y) (e : A.rel x y) : μ (x ⊔ y) = μ x := by
      let q := μ.part (SigmaSublocale.closedSub x)
      have z : q x = 0 := by simp [q,part_closed]
      have b : q y = 0 := (k _ (summand_iff.mpr (μ.part_le _)) x y e).mp z
      rw [show q y = μ (x ⊔ y) - μ x from μ.part_closed x y,tsub_eq_zero_iff_le] at b
      exact le_antisymm b (μ.mono le_sup_left)
    intro x y e
    exact (test x y e).symm.trans ((congrArg μ (sup_comm x y)).trans (test y x (A.symm e)))
  intro l q sub x y e
  let r : FiniteLaw X := ⟨q,finite_of_summand sub⟩
  have k := (carrier_mono (μ := r) (summand_iff.mp sub)).trans l
  change r x = 0 ↔ r y = 0
  rw [carrier_le.mp k x y e]

theorem part_iff :
    partOf plus atZero μ.val A w ↔ w = (μ.part A).val := by
  constructor
  · rintro ⟨s,t,k⟩
    let v : FiniteLaw X := ⟨w,finite_of_summand s⟩
    have l : v ≤ μ.part A := le_part.mpr
      ⟨summand_iff.mp s,(lives_iff (μ := v)).mp t⟩
    have b : μ.part A ≤ v := summand_iff.mp
      (k _ (summand_iff.mpr (μ.part_le _)) (lives_iff.mpr (μ.part_carrier _)))
    exact congrArg val (le_antisymm l b)
  rintro rfl
  refine ⟨summand_iff.mpr (μ.part_le _),lives_iff.mpr (μ.part_carrier _),fun q s k => ?_⟩
  let t : FiniteLaw X := ⟨q,finite_of_summand s⟩
  exact (summand_iff (ν := t)).mpr (le_part.mpr
    ⟨summand_iff.mp s,(lives_iff (μ := t)).mp k⟩)

end FiniteLaw
end SigmaValuation
end
