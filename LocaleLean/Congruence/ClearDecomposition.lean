/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Congruence.SpatialSublocale

/-! # Separating sublocales with clear congruences

Pull back principal ideals of the quotient. They test both inequalities
between quotient elements, even when there are no prime ideals to separate them.
-/

namespace SigmaSublocale
open IdealQuotient
variable {X : Type*} [SigmaFrame X]

/-- Dropping primeness allows these tests to separate arbitrary sublocales. -/
theorem le_iff_clearCongr (A B : SigmaSublocale X) :
    A ≤ B ↔ ∀ I : SigmaIdeal X, clearCongr I ≤ A → clearCongr I ≤ B := by
  refine ⟨fun h I e => e.trans h, ?_⟩
  intro h a b hab
  let π := SigmaSublocale.Quotient.mkHom A
  have test (x : X) : π a ≤ π x ↔ π b ≤ π x := by
    let Q := SigmaIdeal.principal (π x)
    let I := π.idealPullback Q
    have le := (clearCongr_le_iff_isSaturated A I).mpr (idealPullback_isSaturated A Q)
    exact (clearCongr_le_iff_isSaturated B I).mp (h I le) hab
  exact SigmaSublocale.Quotient.mk_eq_mk.mp
    (le_antisymm ((test b).mpr le_rfl) ((test a).mp le_rfl))

/-- Every sublocale is the join of the clear congruences it contains. -/
theorem eq_sSup_clearCongr (A : SigmaSublocale X) :
    A = SigmaSublocale.sSup {Z | ∃ I : SigmaIdeal X, clearCongr I ≤ A ∧ Z = clearCongr I} := by
  apply le_antisymm
  · exact (le_iff_clearCongr _ _).mpr fun I le => SigmaSublocale.le_sSup ⟨I, le, rfl⟩
  · apply SigmaSublocale.sSup_le
    rintro Z ⟨I, le, rfl⟩
    exact le

/-- The general test allows ideals with no largest element. -/
theorem iInf_le_iff_saturated {ι : Type*} (A : ι → SigmaSublocale X) (B : SigmaSublocale X) :
    (⨅ i, A i) ≤ B ↔ ∀ I : SigmaIdeal X,
      (∀ i, SigmaIdeal.IsSaturatedBy I (A i)) → SigmaIdeal.IsSaturatedBy I B := by
  rw [le_iff_clearCongr]
  simp only [_root_.le_iInf_iff, clearCongr_le_iff_isSaturated]

end SigmaSublocale
