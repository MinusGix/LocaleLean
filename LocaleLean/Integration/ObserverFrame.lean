/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.Certification
import LocaleLean.Integration.InteriorRepresentation
import LocaleLean.SublocaleBridge.Manuell418_23

/-! # From countable certification to the frame formula

With countable subcovers, arbitrary joins exist and reduce to countable
joins. This gives a frame, the comparison with ordinary sublocales,
and the answer-table identity. No basis or supply of points is needed.
-/

open SigmaCompleteLattice
noncomputable section
universe u v w

namespace CountableSubcoverProperty
variable {X : Type u} [s : SigmaFrame X] [CountableSubcoverProperty X]

/-- The original lattice operations extend to a frame. Keep this
construction explicit to avoid a second countable-join instance. -/
@[instance_reducible]
def toFrame : Order.Frame X := by
  letI : CompleteLattice X := toCompleteLattice
  refine Order.Frame.ofMinimalAxioms { (inferInstance : CompleteLattice X) with
    inf_sSup_le_iSup_inf := fun U S => ?_ }
  refine (@SigmaFrame.inf_σSup_le X s U (subcover S)).trans (σSup_le _ _ ?_)
  intro n
  rcases subcover_mem_or_bot S n with h | h
  · exact le_iSup₂ (f := fun V _ => U ⊓ V) _ h
  exact inf_le_right.trans (h.le.trans bot_le)

variable (X) in
theorem hereditary :
    letI : Order.Frame X := toFrame
    Frame.IsHereditarilyLindelof X := by
  let _ : Order.Frame X := toFrame
  let _ := s
  apply isHereditarilyLindelof_of_forall_isLindelofElem
  intro U S cover
  let T := Set.range (subcover S) ∩ S
  refine ⟨T, Set.inter_subset_right, (Set.countable_range _).mono Set.inter_subset_left,
    cover.trans ?_⟩
  change σSup (subcover S) ≤ _
  apply σSup_le
  intro i
  rcases subcover_mem_or_bot S i with h | h
  · exact le_sSup (s := T) ⟨Set.mem_range_self i, h⟩
  exact h.le.trans bot_le

theorem countable_eq (f : ℕ → X) :
    letI : Order.Frame X := toFrame
    @σSup X s.toSigmaCompleteLattice f = ⨆ i, f i :=
  by
    let _ : Order.Frame X := toFrame
    exact le_antisymm (@σSup_le X s.toSigmaCompleteLattice f _ (le_iSup f))
      (iSup_le (@le_σSup X s.toSigmaCompleteLattice f))

private theorem eq_sigma {Y : Type*} (a b : SigmaFrame Y)
    (lat : a.toLattice = b.toLattice) (top : a.toTop = b.toTop) (bot : a.toBot = b.toBot)
    (joins : @σSup Y a.toSigmaCompleteLattice = @σSup Y b.toSigmaCompleteLattice) : a = b := by
  rcases a with @⟨@⟨l, @⟨@⟨t, _⟩, @⟨z, _⟩⟩, j, _, _⟩, _⟩
  rcases b with @⟨@⟨m, @⟨@⟨u, _⟩, @⟨y, _⟩⟩, k, _, _⟩, _⟩
  change l = m at lat
  change t = u at top
  change z = y at bot
  change j = k at joins
  cases lat
  cases top
  cases bot
  cases joins
  rfl

variable (X) in
theorem recover :
    @Order.Frame.toSigmaFrame X toFrame = s := by
  exact eq_sigma _ _ rfl rfl rfl (funext (countable_eq (X := X))).symm

variable (X) in
/-- The frame has exactly the σ-sublocales of the original observer. -/
def sublocales :
    letI : Order.Frame X := toFrame
    Sublocale X ≃o @SigmaSublocale X s := by
  let _ : Order.Frame X := toFrame
  have e := Sublocale.orderIsoOfSurjective
    (isℂL_eq_ℂκL_of_isHereditarilyLindelof (hereditary X))
  exact e.trans (by
    suffices build : ∀ a b : SigmaFrame X, a = b → (@SigmaSublocale X a ≃o @SigmaSublocale X b)
      from build _ _ (recover X)
    rintro a _ rfl
    exact OrderIso.refl _)

end CountableSubcoverProperty

namespace LocaleLean.Integration.Certification
open CountableSubcoverProperty
variable {X : Type u} [s : SigmaFrame X] [CountableSubcoverProperty X]
  {Q : Type v} {Ans : Q → Type w}

/-- Choice of an answer on each patch. The menu condition matters on
the degenerate frame, since our countable covers are indexed by ℕ. -/
theorem common_iff_tables (U : ∀ q, Ans q → X) :
    Common (fun q W => ∃ a, W ≤ U q a) ↔
      (∀ q, Nonempty (Ans q)) ∧
      (letI : Order.Frame X := toFrame
       (⨆ f : ∀ q, Ans q, ⨅ q, U q (f q)) = ⊤) := by
  let _ : Order.Frame X := toFrame
  let _ := s
  let T (f : ∀ q, Ans q) := ⨅ q, U q (f q)
  constructor
  · rintro ⟨W, cov, good⟩
    choose a ok using good
    refine ⟨fun q => ⟨a 0 q⟩, top_unique (cov.ge.trans (σSup_le W _ fun i => ?_))⟩
    exact (show W i ≤ T (a i) from le_iInf (ok i)).trans (le_iSup T _)
  rintro ⟨menus, cov⟩
  let S := Set.range T
  refine ⟨subcover S, top_unique (cov.ge.trans (iSup_le fun f => ?_)), fun i q => ?_⟩
  · exact le_σSup_subcover S _ (Set.mem_range_self f)
  rcases subcover_mem_or_bot S i with ⟨f, e⟩ | e
  · exact ⟨f q, e.ge.trans (iInf_le (fun q => U q (f q)) q)⟩
  exact ⟨(menus q).some, e.le.trans bot_le⟩

end LocaleLean.Integration.Certification


namespace LocaleLean.Integration.Conditioning
open CountableSubcoverProperty
variable {X : Type u} [s : SigmaFrame X] [CountableSubcoverProperty X]
  {B : Type v} [t : SigmaFrame B] [CountableSubcoverProperty B] {Q : Type w}

/-- No extra continuity condition is required to preserve arbitrary joins. -/
theorem report_iSup (j : X →σ B) (U : Q → X) :
    letI : Order.Frame X := toFrame
    letI : Order.Frame B := toFrame
    j (⨆ q, U q) = ⨆ q, j (U q) := by
  let _ : Order.Frame X := toFrame
  let _ : Order.Frame B := toFrame
  let _ := s
  let _ := t
  apply le_antisymm _ (iSup_le fun i => j.monotone (le_iSup U i))
  let S := Set.range U
  change j (σSup (CountableSubcoverProperty.subcover S)) ≤ _
  rw [j.map_σSup]
  apply σSup_le
  intro i
  rcases subcover_mem_or_bot S i with ⟨q, e⟩ | e
  · exact (congrArg j e).ge.trans (le_iSup (fun q => j (U q)) q)
  exact (congrArg j e).le.trans (j.map_bot.le.trans bot_le)

namespace ObservationInterior
variable (I : ObservationInterior B) [CountableSubcoverProperty I.Reports]

def report (D : B) : I.Reports := ⟨I.box D, I.idem D⟩

omit [CountableSubcoverProperty B] [CountableSubcoverProperty I.Reports] in
theorem report_le (W : I.Reports) (D : B) : W ≤ I.report D ↔ I.incl W ≤ D :=
  ⟨fun le => le_trans (show W.val ≤ I.box D from le) (I.le D),
    I.greatest W.property⟩

/-- Frame meets of observable interiors are computed by one interior
after the event meet. Validity events themselves need not be open. -/
theorem meet_reports (U : Q → B) :
    letI : Order.Frame B := toFrame
    letI : Order.Frame I.Reports := toFrame
    I.incl (⨅ q, I.report (U q)) = I.box (⨅ q, U q) := by
  let _ : Order.Frame B := toFrame
  let _ := t
  let _ : Order.Frame I.Reports := toFrame
  suffices e : (⨅ q, I.report (U q)) = I.report (⨅ q, U q) from congrArg I.incl e
  apply le_antisymm
  · exact (I.report_le _ _).mpr (le_iInf fun q =>
      (I.report_le _ _).mp (iInf_le (fun q => I.report (U q)) q))
  exact le_iInf fun q => (I.report_le _ _).mpr ((I.le _).trans (iInf_le U q))


/-- The full join over tables is a join of separate interiors.
Taking just one interior after that join can change the answer. -/
theorem common_iff_events {Ans : Q → Type*} (U : ∀ q, Ans q → B) :
    Certification.Common (fun q W => ∃ a, I.incl W ≤ U q a) ↔
      (∀ q, Nonempty (Ans q)) ∧
      (letI : Order.Frame B := toFrame
       (⨆ f : ∀ q, Ans q, I.box (⨅ q, U q (f q))) = ⊤) := by
  simp_rw [← I.report_le]
  rw [Certification.common_iff_tables]
  apply and_congr_right
  intro _
  let _ : Order.Frame B := toFrame
  let _ := t
  let _ : Order.Frame I.Reports := toFrame
  have inj : Function.Injective I.incl := fun _ _ e => Subtype.ext e
  rw [← inj.eq_iff, I.incl.map_top, report_iSup]
  simp_rw [I.meet_reports]

end ObservationInterior
end LocaleLean.Integration.Conditioning

end
