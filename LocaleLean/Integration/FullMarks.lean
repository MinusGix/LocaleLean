/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MarkedFaces
import LocaleLean.Integration.MissingMarks

/-! # What happens if every probability band is marked?

The marking then supplies the entire Boolean order of complemented
regions. Two such presentations with isomorphic band algebras agree
on all probabilities of all complemented regions. A coframe lift from
an all-complemented presentation would force all regions in the target
to be complemented too.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

open LocaleLean.Integration Order
namespace ProbabilityLaw
open FiniteLaw
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {μ : FiniteLaw X} {ν : FiniteLaw Y}
  {G : SigmaSublocale Y → SigmaSublocale X}

def fullMark (f : Random.IsFaithful μ.val) (a : ∀ U, U ∈ Band.marks X) :
    Clopen (SigmaSublocale X) ≃o Band X :=
  OrderIso.ofSurjective (f := {
    toFun := Band.mark X
    inj' := Band.mark_injective (Band.separates_of_faithful f)
    map_rel_iff' := Band.mark_le (Band.separates_of_faithful f) }) a

theorem full_pulls (a : ∀ U, U ∈ Band.marks X) (e : Band Y ≃o Band X) :
    PullsFaces mix mix (markedFaces X) (markedFaces Y) (bandAction e) :=
  (pulls_iff_marks (bandAction_mix e) (lifts_equiv (bandAction_mix e))).mpr
    (fun _ _ => a _)

theorem prices_full (f : Random.IsFaithful μ.val) (a : ∀ U, U ∈ Band.marks X)
    (g : Random.IsFaithful ν.val) (b : ∀ U, U ∈ Band.marks Y)
    (e : Band Y ≃o Band X) :
    ∃ j : Clopen (SigmaSublocale Y) ≃o Clopen (SigmaSublocale X),
      ∀ (p : ProbabilityLaw X) c, (bandAction e p).finite.price c.elt =
        p.finite.price (j c).elt := by
  refine ⟨((fullMark g b).trans e).trans (fullMark f a).symm,fun p c => ?_⟩
  let d := e (fullMark g b c)
  have m : Band.ofRegion ((fullMark f a).symm d).elt = d :=
    (fullMark f a).apply_symm_apply d
  change (bandAction e p).finite.price c.elt = p.finite.price ((fullMark f a).symm d).elt
  rw [← Band.region_price,← Band.region_price,m]
  exact bandAction_price e p (Band.ofRegion c.elt)

theorem onto_of_onto_bands (f : Random.IsFaithful μ.val)
    (b : ∀ U, U ∈ Band.marks Y) (k : IsCoframeMap G) (s : Function.Surjective (bandMap k)) :
    Function.Surjective G := by
  have pre (c : Clopen (SigmaSublocale X)) : ∃ A, G A = c.elt := by
    obtain ⟨U,t⟩ := s (Band.mark X c)
    obtain ⟨d,rfl⟩ := b U
    have r : Band.mark X ⟨_,_,k.isCompl d.isCompl'⟩ = Band.mark X c :=
      (bandMap_region k d.elt).symm.trans t
    exact ⟨_,congrArg Clopen.elt (Band.mark_injective (Band.separates_of_faithful f) r)⟩
  choose H h using pre
  intro A
  refine ⟨⨅ c : avoided A, H c.valᶜ,?_⟩
  rw [k.map_iInf]
  exact (iInf_congr fun c : avoided A => h c.valᶜ).trans (avoidAll_avoided (basis_regions X) A)

theorem no_lift (f : Random.IsFaithful μ.val) (b : ∀ A : SigmaSublocale Y, IsComplemented A)
    (n : ¬ ∀ A : SigmaSublocale X, IsComplemented A) (e : Band Y ≃o Band X) :
    ¬ ∃ H : SigmaSublocale Y → SigmaSublocale X, ∃ k : IsCoframeMap H,
      transport k = bandAction e := by
  rintro ⟨H,k,r⟩
  have m : bandMap k = completeOfIso e :=
    pushBands_injective ((transport_eq_push k).symm.trans r)
  have s : Function.Surjective (bandMap k) := m.symm ▸
    (show Function.Surjective (completeOfIso e) from e.surjective)
  apply n
  intro A
  obtain ⟨B,rfl⟩ := onto_of_onto_bands f (Band.marks_all b) k s A
  obtain ⟨D,t⟩ := b B
  exact ⟨_,k.isCompl t⟩

end ProbabilityLaw
end
