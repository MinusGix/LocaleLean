/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandMorphisms

/-! # Classification of probability spaces with only their midpoint operation

Two σ-frames have isomorphic midpoint structures of probabilities
exactly when their complete Boolean algebras of bands are isomorphic.
The isomorphisms themselves correspond, including the empty case.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace ProbabilityLaw
open FiniteLaw
variable {X Y Z : Type*} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  {F : ProbabilityLaw X → ProbabilityLaw Y} {p q : ProbabilityLaw X}
  {U V : Band X} {h : CompleteLatticeHom (Band Y) (Band X)}

def completeOfIso (e : Band Y ≃o Band X) : CompleteLatticeHom (Band Y) (Band X) where
  toFun := e
  map_sSup' s := by rw [e.map_sSup,sSup_image]
  map_sInf' s := by rw [e.map_sInf,sInf_image]

def bandAction (e : Band Y ≃o Band X) : ProbabilityLaw X ≃ ProbabilityLaw Y where
  toFun := pushBands (completeOfIso e)
  invFun := pushBands (completeOfIso e.symm)
  left_inv p := by
    apply onBands_injective
    ext U
    rw [pushBands_price,pushBands_price]
    exact congrArg p.onBands.val (e.apply_symm_apply U)
  right_inv p := by
    apply onBands_injective
    ext U
    rw [pushBands_price,pushBands_price]
    exact congrArg p.onBands.val (e.symm_apply_apply U)

theorem bandAction_price (e : Band Y ≃o Band X) (p : ProbabilityLaw X) (U : Band Y) :
    (bandAction e p).onBands U = p.onBands (e U) := pushBands_price _ _ _

theorem bandAction_mix (e : Band Y ≃o Band X) (p q : ProbabilityLaw X) :
    bandAction e (mix p q) = mix (bandAction e p) (bandAction e q) :=
  pushBands_mix (completeOfIso e) p q

theorem bandAction_injective :
    Function.Injective (bandAction (X := X) (Y := Y)) := by
  intro e d k
  apply OrderIso.ext
  funext U
  apply band_ext
  intro p
  rw [← bandAction_price,← bandAction_price,k]

variable {E : ProbabilityLaw X ≃ ProbabilityLaw Y}
  (a : ∀ p q, E (mix p q) = mix (E p) (E q))

theorem lifts_equiv (a : ∀ p q, E (mix p q) = mix (E p) (E q)) :
    Lifts mix mix E := by
  intro p x y t
  exact ⟨E.symm x,E.symm y,E.injective (by rw [a]; simpa using t),
    E.apply_symm_apply _,E.apply_symm_apply _⟩

theorem symm_midpoint (a : ∀ p q, E (mix p q) = mix (E p) (E q)) (p q : ProbabilityLaw Y) :
    E.symm (mix p q) = mix (E.symm p) (E.symm q) :=
  E.injective (by rw [a]; simp)

include a in
theorem band_equiv : ∃! e : Band Y ≃o Band X, E = bandAction e := by
  let b := symm_midpoint a
  let g := pullBands a (lifts_equiv a)
  let k := pullBands b (lifts_equiv b)
  have l (V) : k (g V) = V := by
    apply band_ext
    intro p
    change p.onBands (pullBands b _ (pullBands a _ V)) = _
    rw [← pulls,← pulls,E.apply_symm_apply]
  have r (U) : g (k U) = U := by
    apply band_ext
    intro p
    change p.onBands (pullBands a _ (pullBands b _ U)) = _
    rw [← pulls,← pulls,E.symm_apply_apply]
  let e : Band Y ≃o Band X := {
    toFun := g
    invFun := k
    left_inv := l
    right_inv := r
    map_rel_iff' := fun {U V} => ⟨fun t => (l U).ge.trans
      ((k.asSigma.monotone t).trans (l V).le),fun t => g.asSigma.monotone t⟩ }
  have h : E = bandAction e := Equiv.ext fun p => onBands_injective (ext fun U =>
    (pulls a (lifts_equiv a) p U).trans (bandAction_price e p U).symm)
  exact ⟨e,h,fun d m => bandAction_injective (m.symm.trans h)⟩

theorem midpoint_equiv_iff :
    (∃ E : ProbabilityLaw X ≃ ProbabilityLaw Y, ∀ p q, E (mix p q) = mix (E p) (E q)) ↔
      Nonempty (Band Y ≃o Band X) := by
  refine ⟨fun ⟨_,k⟩ => ?_,fun ⟨e⟩ => ⟨_,bandAction_mix e⟩⟩
  obtain ⟨e,_,_⟩ := band_equiv k
  exact ⟨e⟩

end ProbabilityLaw
end
