/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ProbabilityMaps

/-! # Isomorphisms need only the operation and relation

A bijection of the probability sets that preserves midpoints and
preserves and reflects same observable zeros induces a unique
isomorphism of the logics. For probabilities on opens every
σ-frame homomorphism acts on the probabilities.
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
variable {E : ProbabilityLaw L ≃ ProbabilityLaw M}
include a b

theorem iso_iff : IsIso mix R mix T E ↔
    ∃! e : Y ≃o X, ∀ p y, E p (j y) = p (i (e y)) := by
  constructor
  · intro k
    obtain ⟨f,g,_⟩ := (a.map_iff b).mp k.isMap
    obtain ⟨u,v,_⟩ := (b.map_iff a).mp k.symm.isMap
    have l (y : Y) : u (f y) = y := by
      apply b.unique
      intro q
      rw [← v,← g,E.apply_symm_apply]
    have r (x : X) : f (u x) = x := by
      apply a.unique
      intro p
      rw [← g,← v,E.symm_apply_apply]
    let e : Y ≃o X := {
      toFun := f
      invFun := u
      left_inv := l
      right_inv := r
      map_rel_iff' := fun {x y} => ⟨fun h => (l x).ge.trans ((u.monotone h).trans (l y).le),
        fun h => f.monotone h⟩ }
    exact ⟨e,g,fun d h => OrderIso.ext <| funext fun y =>
      a.unique fun p => (h p y).symm.trans (g p y)⟩
  rintro ⟨e,h,_⟩
  refine ⟨(a.map_of_prices b (g := e) h).affine,fun p q => ?_⟩
  rw [a.relation,b.relation]
  simp only [h]
  exact e.surjective.forall

end Model

section Push
universe u
variable {A B : Type u} [SigmaFrame A] [SigmaFrame B]
  (μ : SigmaValuation A) [μ.IsFiniteValuation] (f : Random.IsFaithful μ)
  (ν : SigmaValuation B) [ν.IsFiniteValuation] (g : Random.IsFaithful ν)
  {K : ProbabilityLaw A → ProbabilityLaw B}

/-- The action of a locale map on laws. -/
def push (h : B →σ A) (p : ProbabilityLaw A) : ProbabilityLaw B :=
  ⟨p.val.map h,⟨by rw [map_apply,h.map_top,p.top]⟩⟩

theorem push_apply (h : B →σ A) (p : ProbabilityLaw A) (u : B) :
    push h p u = p (h u) := rfl

include f g

/-- For probabilities on opens the correspondence is full and faithful. -/
theorem map_iff_push :
    IsMap mix Same mix Same K ↔ ∃! h : B →σ A, K = push h := by
  rw [(open_model μ f).map_iff (open_model ν g)]
  apply existsUnique_congr
  intro h
  exact ⟨fun e => funext fun p => ext (e p),fun e p y => by rw [e]; rfl⟩

theorem push_isMap (h : B →σ A) : IsMap mix Same mix Same (push h) :=
  (open_model μ f).map_of_prices (open_model ν g) (g := h) fun _ _ => rfl

end Push

end ProbabilityLaw
end
