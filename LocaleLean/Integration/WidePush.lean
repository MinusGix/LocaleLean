/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.WideExtensions
import LocaleLean.Integration.PointJoins
import LocaleLean.Integration.ExactLaws

/-! # Sending the cube laws through a map

It suffices that the images of evaluation points away from the origin
detect countable joins. Pullback itself need not preserve countable joins.
-/

namespace LocaleLean.Integration.WideCube
open SigmaSublocale SigmaCompleteLattice SigmaValuation
open scoped ENNReal
noncomputable section

variable {D : Set Index} (large : ¬ Small Dᶜ)

theorem outside_support (large : ¬ Small Dᶜ) {K : Set Index} (s : Small K) :
    ∃ x, x ≠ origin ∧ Set.EqOn x origin (K ∪ D) := by
  classical
  obtain ⟨i,d,k⟩ : ∃ i, i ∉ D ∧ i ∉ K := by
    by_contra! h
    obtain ⟨f,u⟩ := s
    exact large ⟨f,fun i e => u (h i e)⟩
  let x : Cube := fun j => if i = j then true else false
  refine ⟨x,fun e => ?_,fun j m => ?_⟩
  · simpa [x,origin] using congrFun e i
  have ne : i ≠ j := fun e => (e.symm ▸ m : i ∈ K ∪ D).elim k d
  simp [x,ne,origin]

include large in
theorem contains_off {K : Set Index} (s : Small K) {Z : Region}
    (h : ∀ x, x ≠ origin → Set.EqOn x origin (K ∪ D) → kernel (point x) ≤ Z) :
    Contains (K ∪ D) Z := by
  intro x l
  by_cases n : x ≠ origin
  · exact h x n l
  rw [not_ne_iff.mp n]
  intro a b r
  obtain ⟨t,c,p⟩ := a.property
  obtain ⟨u,d,q⟩ := b.property
  obtain ⟨y,ne,z⟩ := outside_support large (s.union (small_of_countable (c.union d)))
  have e : (y ∈ a.val) = (y ∈ b.val) :=
    h y ne (z.mono (Set.union_subset_union_left _ Set.subset_union_left)) a b r
  have v : Set.EqOn y origin (t ∪ u) :=
    z.mono (Set.subset_union_right.trans Set.subset_union_left)
  exact (propext (p (v.mono Set.subset_union_left))).symm.trans
    (e.trans (propext (q (v.mono Set.subset_union_right))))

variable {Y : Type*} [SigmaFrame Y] (f : Y →σ Events)
  (good : ∀ x, x ≠ origin → DetectsJoins (kernel ((point x).comp f)))

include large good in
theorem pulled_join (a : ℕ → SigmaSublocale Y) :
    extension D (pullback f (σSup a)) = extension D (σSup (pullback f ∘ a)) := by
  classical
  rw [extension_apply,extension_apply]
  refine if_congr ⟨?_,fun h => accepts_mono h (σSup_le _ _ fun i =>
    pullback_mono f (le_σSup a i))⟩ rfl rfl
  rintro ⟨K,s,t⟩
  refine ⟨K,s,contains_off large s fun x ne z => ?_⟩
  have l : kernel ((point x).comp f) ≤ σSup a :=
    (gc_directImage_pullback f _ _).mpr (t x z)
  obtain ⟨i,h⟩ := good x ne _ l
  exact ((gc_directImage_pullback f _ _).mp h).trans (le_σSup (pullback f ∘ a) i)

/-- The law sees countable joins correctly even when the exceptional
point at the origin fails to see them. -/
def push (large : ¬ Small Dᶜ)
    (good : ∀ x, x ≠ origin → DetectsJoins (kernel ((point x).comp f))) :
    SigmaValuation (SigmaSublocale Y) where
  toFun A := extension D (pullback f A)
  map_bot' := by rw [pullback_bot,SigmaValuation.map_bot]
  monotone' := fun _ _ l => (extension D).mono (pullback_mono f l)
  modular' A B := by rw [pullback_sup,pullback_inf,(extension D).modular]
  σcontinuous' a ma := by
    rw [pulled_join large f good]
    exact (extension D).σcontinuous (f := pullback f ∘ a)
      (fun _ _ l => pullback_mono f (ma l))

instance : (push f large good).IsProbabilityValuation :=
  ⟨by change extension D (pullback f ⊤) = 1
      rw [pullback_top,IsProbabilityValuation.measure_top]⟩

theorem push_opens : (push f large good).onOpens = dirac ((point origin).comp f) := by
  apply SigmaValuation.ext
  intro a
  change extension D (pullback f (openSub a)) = _
  rw [pullback_openSub]
  exact DFunLike.congr_fun (agrees D) (f a)

end
end LocaleLean.Integration.WideCube
