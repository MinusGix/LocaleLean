/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExactMaps
import LocaleLean.SigmaSublocale.IdealLattice

/-! # A formula for the induced map on the two successive completions

First evaluate the action on an upper filter by meeting the images of
its members. Then evaluate it on a bounded-join ideal by joining those
values. Justification uses local null coverage, even for maps which
do not preserve arbitrary joins.
-/

namespace Order
noncomputable section

abbrev ExactCompletion (P : Type*) [PartialOrder P] := BoundedJoinIdeal (SigmaFilter P)

namespace ExactCompletion
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

def principal (p : P) : ExactCompletion P := BoundedJoinIdeal.principal (SigmaFilter.principal p)

def meet (f : P → Q) (I : SigmaFilter P) : ExactCompletion Q :=
  ⨅ p ∈ I.val, principal (f p)

def extend (f : P → Q) (S : ExactCompletion P) : ExactCompletion Q :=
  ⨆ I ∈ S.val, meet f I

end ExactCompletion
end
end Order

open Order
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm SigmaSublocale
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "W" => ExactCompletion Exact
local notation "μ" => randomValuation

theorem fromExact_principal (p : Exact) : fromExact p.val.val = ExactCompletion.principal p := by
  apply Subtype.ext
  apply Set.ext
  intro I
  obtain ⟨q,rfl⟩ := ((μ).exactReconstruction random_fitted).surjective I
  rw [fromExact_apply]
  exact (SigmaFilter.le_principal_iff (F := (μ).exactReconstruction random_fitted q)
    (p := p)).symm

variable {F : L → L} (h : IsCoframeMap F) {f : Exact → Exact}
    (agree : ∀ p, F p.val.val = (f p).val.val)
include h agree

theorem fromExact_meet (p : Piece) :
    fromExact (F p.val) = ExactCompletion.meet f ((μ).exactReconstruction random_fitted p) := by
  rw [(μ).eq_meet_exact random_fitted p,h.map_iInf,fromExact.map_iInf]
  unfold ExactCompletion.meet
  apply iInf_congr
  intro q
  rw [h.map_iInf,fromExact.map_iInf,agree,fromExact_principal]
  rfl

theorem fromExact_extend (A : L) :
    fromExact (F A) = ExactCompletion.extend f (fromExact A) := by
  rw [h.from_null random_fitted cheapCovers random_basis A,fromExact.map_iSup]
  unfold ExactCompletion.extend
  rw [← ((μ).exactReconstruction random_fitted).surjective.iSup_comp]
  apply iSup_congr
  intro p
  rw [fromExact_apply,fromExact.map_iSup,fromExact_meet h agree]

theorem fromExact_coframe : IsCoframeMap (ExactCompletion.extend f) := by
  have e : ExactCompletion.extend f = fromExact ∘ F ∘ fromExact.symm := by
    funext I
    rw [Function.comp_apply,Function.comp_apply,fromExact_extend h agree,
      fromExact.apply_symm_apply]
  rw [e]
  exact ((IsCoframeMap.of_iso fromExact.symm).comp h).comp (IsCoframeMap.of_iso fromExact)

omit h agree in
theorem test_iff_extend (g : Exact → Exact) :
    TestAction g ↔ IsCoframeMap (ExactCompletion.extend g) ∧
      ∀ p, ExactCompletion.extend g (ExactCompletion.principal p) =
        ExactCompletion.principal (g p) := by
  constructor
  · intro t
    obtain ⟨G,⟨k,r⟩,_⟩ := (exact_action_iff g).mp t
    refine ⟨fromExact_coframe k r,fun p => ?_⟩
    rw [← fromExact_principal,← fromExact_extend k r,r,fromExact_principal]
  rintro ⟨k,r⟩
  have c := ((IsCoframeMap.of_iso fromExact).comp k).comp (IsCoframeMap.of_iso fromExact.symm)
  have e (p : Exact) :
      (fromExact.symm ∘ ExactCompletion.extend g ∘ fromExact) p.val.val = (g p).val.val := by
    rw [Function.comp_apply,Function.comp_apply,fromExact_principal,r,← fromExact_principal,
      fromExact.symm_apply_apply]
  exact (exact_action_iff _).mpr ⟨_,⟨c,e⟩,fun _ u =>
    u.1.ext_exact random_fitted cheapCovers random_basis c (fun p => (u.2 p).trans (e p).symm)⟩

end CantorSpace.NullPieces
end
