/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullCriterion
import LocaleLean.SigmaSublocale.TraceImage

/-! # Which ideals and which intervals?

Individual image and separation tests still apply when the whole
bounded-join completion fails. On a countably based fitted σ-frame
the atom criterion extends to arbitrary laws by including a relative
σ-finiteness condition.
-/

namespace SigmaValuation
open Order BoundedJoinIdeal SigmaSublocale SigmaCompleteLattice
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) (fit : IsFitted X)

/-- Join of the null pieces lying inside the core, in the ambient lattice. -/
noncomputable def visibleCore : SigmaSublocale X :=
  (trace μ.nullPieces_lower μ.nullCore).realize

theorem visibleCore_le : μ.visibleCore ≤ μ.nullCore :=
  (gc_realize_trace μ.nullPieces_lower).l_u_le _

theorem test_of_basis (basis : SigmaFrame.HasCountableBasis X) : μ.CompletionTest :=
  μ.test_of_iso ((comapOrderIso _).trans (μ.nullIntervalIso basis))

include fit

section
variable [IsSigmaFiniteValuation μ]

/-- Separation on an arbitrary downset. -/
theorem trace_injOn_iff (A : SigmaSublocale X) :
    Set.InjOn (trace μ.nullPieces_lower) (Set.Iic A) ↔ A ⊓ μ.nullCore ≤ μ.visibleCore :=
  BoundedJoinIdeal.injOn_iff μ.nullPieces_lower μ.nullPieces_closed
    (fun a => (μ.le_nullCore_iff a).mpr) complemented_separate
    (comapOrderIso _) (μ.nullCore_generated fit) A

/-- Ambient image test for one ideal. -/
theorem trace_image_iff (I : BoundedJoinIdeal μ.nullPieces) :
    (∃ A, trace μ.nullPieces_lower A = I) ↔
      I.realize ⊓ μ.visibleCore = (I ⊓ trace μ.nullPieces_lower μ.nullCore).realize :=
  BoundedJoinIdeal.image_iff μ.nullPieces_lower μ.nullPieces_closed
    (fun a => (μ.le_nullCore_iff a).mpr) complemented_separate
    (comapOrderIso _) (μ.nullCore_generated fit) I

theorem trace_surjective_iff :
    Function.Surjective (trace μ.nullPieces_lower) ↔
      ∀ I : BoundedJoinIdeal μ.nullPieces, I ⊓ trace μ.nullPieces_lower μ.nullCore = ⊥ →
        I.realize ⊓ μ.visibleCore = ⊥ :=
  surjective_iff_disjoint μ.nullPieces_lower μ.nullPieces_closed
    (fun a => (μ.le_nullCore_iff a).mpr) complemented_separate
    (comapOrderIso _) (μ.nullCore_generated fit)

theorem trace_surjective_of_visibleCore_bot (h : μ.visibleCore = ⊥) :
    Function.Surjective (trace μ.nullPieces_lower) :=
  (μ.trace_surjective_iff fit).mpr fun _ _ => by rw [h,inf_bot_eq]

end

/-- Ambient description of the entire recoverable interval for an
arbitrary law on a countably based fitted σ-frame. -/
theorem le_join_null_iff_cover_atoms (basis : SigmaFrame.HasCountableBasis X)
    (A : SigmaSublocale X) :
    A ≤ SupSet.sSup μ.nullPieces ↔
      (∃ u : ℕ → X, (∀ i, μ (u i) ≠ ⊤) ∧ A ≤ openSub (σSup u)) ∧
      ∀ P ≤ A, IsAtom P → μ.outerSub P = 0 := by
  constructor
  · intro sub
    obtain ⟨u,fin,le⟩ := μ.finite_cover_of_test (μ.test_of_basis basis)
    refine ⟨⟨u,fin,sub.trans le⟩,fun P pa atom => ?_⟩
    by_contra nz
    apply atom.ne_bot
    rw [← realize_trace basis.generated μ.nullPieces_lower μ.nullPieces_closed (pa.trans sub)]
    apply bot_unique
    apply _root_.sSup_le
    rintro _ ⟨p,hp,rfl⟩
    have pp : p.val ≤ P := hp
    exact (atom.lt_iff.mp (lt_of_le_of_ne pp fun e =>
      nz (show P ∈ μ.nullPieces from e ▸ p.property))).le
  rintro ⟨⟨u,fin,cover⟩,atoms⟩
  obtain ⟨ν,f,eq⟩ := μ.finite_on_cover u fin
  have le := (ν.le_join_null_iff basis fit A).mpr fun P pa atom =>
    (eq P (pa.trans cover)).mpr (atoms P pa atom)
  rw [← realize_trace basis.generated ν.nullPieces_lower ν.nullPieces_closed le]
  apply _root_.sSup_le
  rintro _ ⟨p,hp,rfl⟩
  exact _root_.le_sSup ((eq p (le_trans hp cover)).mp p.property)

/-- In particular, full recovery also detects failure of σ-finiteness. -/
theorem null_cover_iff_sigmaFinite_atoms (basis : SigmaFrame.HasCountableBasis X) :
    SupSet.sSup μ.nullPieces = ⊤ ↔
      μ.IsSigmaFiniteValuation ∧ ∀ P, IsAtom P → μ.outerSub P = 0 := by
  constructor
  · intro h
    have fin := μ.sigmaFinite_of_test_of_cover (μ.test_of_basis basis) h
    exact ⟨fin, fun P => (μ.le_join_null_iff_sigmaFinite fit basis ⊤).mp h.ge P le_top⟩
  rintro ⟨fin,h⟩
  exact top_unique ((μ.le_join_null_iff_sigmaFinite fit basis ⊤).mpr fun P _ => h P)

end SigmaValuation
