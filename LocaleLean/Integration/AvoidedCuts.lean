/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IntervalCuts
import LocaleLean.Integration.RegularExact
import LocaleLean.Integration.NullSupersets
import LocaleLean.Integration.NoExactJoins

/-! # Recovering the ambient decisions missing a region with no exact part

The small complemented cuts of the upper interval are precisely the
projections of the complemented regions disjoint from the base. This
also works when some other decisions in the interval have no lift.
-/

open Order SigmaSublocale LocaleLean.Integration
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : FiniteLaw X}
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
  (f : Random.IsFaithful μ.val)
  {R G T : SigmaSublocale X}
local notation "L" => SigmaSublocale X

open Order.IntervalWitness
variable {M : Type*} [Coframe M] (h : NoGDeltaPart T) (e : Set.Icc T ⊤ ≃o M)
local notation "q" => quotient (le_top (a := T)) e
local notation "m" => coframe (le_top (a := T)) e

include f g h in
theorem no_exact_rare : IsRare T :=
  (Random.null_iff_rare μ.val (Conditioning.fitted_of_clopens g) f T).mp
    (h.null f (Conditioning.fitted_of_clopens g))

include g b f h in
theorem lift_small {c : Clopen M} (d : c ∈ smallCuts M) :
    ∃ a : Clopen L, T ≤ a.compl ∧ (m).clopens a = c := by
  let z := e.symm c.compl
  have k : IsGDelta z.val := (tests_top (Conditioning.fitted_of_clopens g) _).mp
    ((tests_icc z (basis_regions X) isLindelof_sigmaSublocale_dual).mpr
      (HasCountableMeetWitness.map e.symm d))
  have v : q z.val = c.compl := (congrArg e (intervalProjection_fixed le_top z)).trans
    (e.apply_symm_apply _)
  have t : q (￢z.val) = c.elt := by
    rw [(m).map_hnot (onto le_top e) (upper_support e (no_exact_rare g f h)),v,
      c.isCompl'.symm.hnot_eq]
  have w : ￢z.val ⊓ z.val ≤ T := (upper_kill e _).mp
    (by rw [(m).map_inf,t,v,c.isCompl'.inf_eq_bot])
  exact ⟨⟨_,_,exact_complement g b f k h w⟩,z.property.1,Clopen.ext t⟩

def projectCut (x : avoided T) : smallCuts M :=
  ⟨(m).clopens x.val,witness e (basis_regions X) isLindelof_sigmaSublocale_dual x.property⟩

def avoidedIso : ↥(avoided T) ≃o ↥(smallCuts M) := by
  let p : ↥(avoided T) ↪o ↥(smallCuts M) :=
    OrderEmbedding.ofMapLEIff (projectCut e) fun x y =>
      (m).reflects_clopens (upper_support e (no_exact_rare g f h)) x.val y.val
  apply OrderIso.ofSurjective p
  intro c
  obtain ⟨a,l,u⟩ := lift_small g b f h e c.property
  exact ⟨⟨a,l⟩,Subtype.ext u⟩

theorem avoidedIso_apply (x : avoided T) : avoidedIso g b f h e x = projectCut e x := rfl

include g b f h in
theorem small_marked : smallCuts M ⊆ decisions e := by
  intro c d
  obtain ⟨a,_,k⟩ := lift_small g b f h e d
  exact ⟨a,k⟩

end SigmaValuation.FiniteLaw
end
