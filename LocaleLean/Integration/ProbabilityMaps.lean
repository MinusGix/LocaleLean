/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ProbabilityModel

/-! # Recovering σ-locale maps by their effect on probabilities

Preservation of recovered zero sets gives countable joins. With
certainty one recovers the prices and hence finite meets by modularity.
This works uniformly for laws on opens and laws on regions.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace ProbabilityLaw
variable {L M : Type*} [SigmaCompleteLattice L] [SigmaCompleteLattice M]
  {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {i : X → L} {j : Y → M}
  {R : ProbabilityLaw L → ProbabilityLaw L → Prop}
  {T : ProbabilityLaw M → ProbabilityLaw M → Prop}
  {F : ProbabilityLaw L → ProbabilityLaw M}

namespace Model
variable (a : Model i R) (b : Model j T)
include a

theorem test (x : X) : zeroSet (i x) ∈ family mix R :=
  a.represents.image ▸ Set.mem_range_self (f := zeroSet ∘ i) x

theorem unique_zero {x y : X} (e : ∀ p : ProbabilityLaw L, p (i x) = 0 ↔ p (i y) = 0) :
    x = y := by
  have z : (zeroSet ∘ i) x = (zeroSet ∘ i) y := Set.ext e
  exact le_antisymm ((a.represents.le_iff _ _).mpr z.ge) ((a.represents.le_iff _ _).mpr z.le)

theorem unique {x y : X} (e : ∀ p : ProbabilityLaw L, p (i x) = p (i y)) : x = y :=
  a.unique_zero fun p => by rw [e p]

theorem modular (p : ProbabilityLaw L) (x y : X) :
    p (i x) + p (i y) = p (i (x ⊔ y)) + p (i (x ⊓ y)) := by
  obtain ⟨q,e⟩ := a.evaluates p
  rw [e,e,e,e]
  exact q.val.modular x y

theorem zero_join (p : ProbabilityLaw L) (u : ℕ → X) :
    p (i (σSup u)) = 0 ↔ ∀ n, p (i (u n)) = 0 := by
  obtain ⟨q,e⟩ := a.evaluates p
  simp only [e,q.val.zero_σSup]

theorem zero_sup (p : ProbabilityLaw L) (x y : X) :
    p (i (x ⊔ y)) = 0 ↔ p (i x) = 0 ∧ p (i y) = 0 := by
  obtain ⟨q,e⟩ := a.evaluates p
  simp only [e,q.val.zero_sup]

include b

theorem realize_map (h : IsMap mix R mix T F) :
    ∃ g : Y → X, ∀ p y, F p (j y) = p (i (g y)) := by
  have test (y : Y) : ∃ x : X, zeroSet (i x) = F ⁻¹' zeroSet (j y) :=
    (Set.ext_iff.mp a.represents.image _).mpr (h.pre _ (b.test y))
  choose g e using test
  exact ⟨g,fun p y => price_of_map h (b.test y) (e y) (a.decisive _) (b.decisive _) p⟩

theorem hom_of_prices {g : Y → X} (e : ∀ p y, F p (j y) = p (i (g y))) :
    ∃ f : Y →σ X, ∀ p y, F p (j y) = p (i (f y)) := by
  have sup (x y : Y) : g (x ⊔ y) = g x ⊔ g y := by
    apply a.unique_zero
    intro p
    rw [a.zero_sup,← e,← e,← e,b.zero_sup]
  refine ⟨{ toFun := g, map_inf' := ?_, map_top' := ?_, map_bot' := ?_, map_σSup' := ?_ },e⟩
  · intro x y
    apply a.unique
    intro p
    apply (ENNReal.add_right_inj (p.val.measure_ne_top (i (g x ⊔ g y)))).mp
    rw [← a.modular,← sup,← e,← e,← e,← e,← b.modular]
  · apply a.unique
    intro p
    obtain ⟨q,l⟩ := a.evaluates p
    obtain ⟨r,h⟩ := b.evaluates (F p)
    rw [← e,h,l,q.top,r.top]
  · apply a.unique
    intro p
    obtain ⟨q,l⟩ := a.evaluates p
    obtain ⟨r,h⟩ := b.evaluates (F p)
    rw [← e,h,l,q.bot,r.bot]
  · intro u
    apply a.unique_zero
    intro p
    rw [← e,a.zero_join,b.zero_join]
    exact forall_congr' fun n => by rw [e]

theorem map_of_prices {g : Y → X} (e : ∀ p y, F p (j y) = p (i (g y))) :
    IsMap mix R mix T F := by
  have eq (y : Y) : F ⁻¹' zeroSet (j y) = zeroSet (i (g y)) :=
    Set.ext fun p => by
      change F p (j y) = 0 ↔ p (i (g y)) = 0
      rw [e]
  have rep (W) (w : W ∈ family mix T) : ∃ y, zeroSet (j y) = W :=
    (Set.ext_iff.mp b.represents.image _).mpr w
  constructor
  · intro p q
    apply b.separates
    intro y
    rw [e,mix_apply,mix_apply,e,e]
  · intro W w
    obtain ⟨y,rfl⟩ := rep _ w
    rw [eq]
    exact a.test _
  intro W w p
  obtain ⟨y,rfl⟩ := rep _ w
  rw [eq,(a.decisive _).component,(b.decisive _).component,realPrice,realPrice,e]
  exact id

/-- Exact recognition of deterministic maps, using only midpoints
and the observable zero partitions. -/
theorem map_iff : IsMap mix R mix T F ↔
    ∃! f : Y →σ X, ∀ p y, F p (j y) = p (i (f y)) := by
  constructor
  · intro h
    obtain ⟨_,e⟩ := a.realize_map b h
    obtain ⟨f,k⟩ := a.hom_of_prices b e
    exact ⟨f,k,fun g l => SigmaFrameHom.ext fun y =>
      a.unique fun p => (l p y).symm.trans (k p y)⟩
  rintro ⟨f,e,_⟩
  exact a.map_of_prices b (g := f) e

end Model

end ProbabilityLaw
end
