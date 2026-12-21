/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MixtureFaces

/-! # Intrinsic maps on spaces of probabilities

A map must commute with fair mixtures, take recovered zero sets
back to recovered zero sets, and preserve certainty. For an
isomorphism the data reduce to the operation and the relation.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace NullMixtures
variable {D E H : Type*} {m : D → D → D} {n : E → E → E} {k : H → H → H}
  {R : D → D → Prop} {T : E → E → Prop} {V : H → H → Prop}
  {F : D → E} {G : E → H}

/-- A condition on sets equipped with an operation and a relation. -/
structure IsMap (m : D → D → D) (R : D → D → Prop)
    (n : E → E → E) (T : E → E → Prop) (F : D → E) : Prop where
  affine : ∀ p q, F (m p q) = n (F p) (F q)
  pre : ∀ W ∈ family n T, F ⁻¹' W ∈ family m R
  reflects : ∀ W ∈ family n T, ∀ p, HasComponent n W (F p) → HasComponent m (F ⁻¹' W) p

theorem IsMap.id : IsMap m R m R _root_.id :=
  ⟨fun _ _ => rfl,fun _ a => a,fun _ _ _ a => a⟩

theorem IsMap.comp (b : IsMap n T k V G) (a : IsMap m R n T F) :
    IsMap m R k V (G ∘ F) where
  affine p q := by simp only [Function.comp_apply,a.affine,b.affine]
  pre W w := a.pre _ (b.pre W w)
  reflects W w p h := a.reflects _ (b.pre W w) p (b.reflects W w (F p) h)

structure IsIso (m : D → D → D) (R : D → D → Prop)
    (n : E → E → E) (T : E → E → Prop) (e : D ≃ E) : Prop where
  affine : ∀ p q, e (m p q) = n (e p) (e q)
  rel : ∀ p q, R p q ↔ T (e p) (e q)

namespace IsIso
variable {e : D ≃ E} (h : IsIso m R n T e)
include h

theorem symm : IsIso n T m R e.symm where
  affine p q := e.injective (by rw [h.affine]; simp)
  rel p q := by rw [h.rel]; simp

theorem pre_cone (p : D) : e ⁻¹' cone n T (e p) = cone m R p := by
  ext q
  change T (e p) (n (e p) (e q)) ↔ R p (m p q)
  rw [← h.affine,h.rel]

theorem isMap : IsMap m R n T e where
  affine := h.affine
  pre W w := by
    rcases w with rfl|⟨p,rfl⟩
    · exact Or.inl rfl
    obtain ⟨q,rfl⟩ := e.surjective p
    exact Or.inr ⟨_,(h.pre_cone q).symm⟩
  reflects W _ p z := by
    have i := z.map e.symm h.symm.affine (W := e ⁻¹' W) (fun x a => by simpa using a)
    rwa [e.symm_apply_apply] at i

end IsIso

end NullMixtures

namespace ProbabilityLaw
variable {L M : Type*} [SigmaCompleteLattice L] [SigmaCompleteLattice M]
  {R : ProbabilityLaw L → ProbabilityLaw L → Prop}
  {T : ProbabilityLaw M → ProbabilityLaw M → Prop}
  {F : ProbabilityLaw L → ProbabilityLaw M} {x : L} {y : M}

/-- Inverse images of impossibility and preservation of certainty
imply exact preservation of the probability of this test. -/
theorem price_of_map (h : IsMap mix R mix T F) (w : zeroSet y ∈ family mix T)
    (e : zeroSet x = F ⁻¹' zeroSet y) (a : Decisive x) (b : Decisive y)
    (p : ProbabilityLaw L) : F p y = p x := by
  have s : Score mix (zeroSet x) (fun q => realPrice y (F q)) := by
    refine ⟨fun q => (price_score y).range _,?_,?_⟩
    · rw [e]
      exact fun q k => real_zero.mpr k
    intro q r
    rw [h.affine,(price_score y).affine]
  have i := a.identify s fun q k => (b.certain _).mp fun v => (a.certain _).mpr k
    (e.symm ▸ h.reflects _ w q v)
  exact (ENNReal.toReal_eq_toReal_iff' ((F p).val.measure_ne_top _) (p.val.measure_ne_top _)).mp
    (congrFun i p)

end ProbabilityLaw
end
