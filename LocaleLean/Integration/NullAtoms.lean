/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullReconstruction
import LocaleLean.SigmaSublocale.Lindelof

/-! # Positive sublocale atoms are precisely the obstruction

On a countably based fitted σ-frame with a finite valuation, a region
is a join of null pieces iff every atom below it has outer mass zero.
Here an atom is a minimal nonempty σ-sublocale.
-/

namespace SigmaValuation
open SigmaSublocale LocaleLean.Integration
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]

private theorem mass_finite (Z : SigmaSublocale X) : μ.outerSub Z ≠ ⊤ :=
  ne_top_of_le_ne_top (μ.measure_ne_top ⊤) (μ.outerSub_le_top Z)

/-- If a region contains no positive atom, it has nonempty parts
contained in arbitrarily cheap ambient opens. -/
theorem small_part (fit : IsFitted X) {A : SigmaSublocale X} (ne : A ≠ ⊥)
    (atoms : ∀ P ≤ A, IsAtom P → μ.outerSub P = 0) {r : ℝ} (hr : 0 < r) :
    ∃ V, (μ V).toReal < r ∧ A ⊓ openSub V ≠ ⊥ := by
  by_contra! bad
  have lower (B : SigmaSublocale X) (le : B ≤ A) (nz : B ≠ ⊥) :
      r ≤ (μ.outerSub B).toReal := by
    by_contra! lt
    obtain ⟨V, hv⟩ := iInf_lt_iff.mp ((ENNReal.lt_ofReal_iff_toReal_lt
      (μ.mass_finite B)).mpr lt)
    obtain ⟨sub, cheap⟩ := iInf_lt_iff.mp hv
    exact nz (bot_unique ((le_inf le sub).trans
      (bad V (ENNReal.toReal_lt_of_lt_ofReal cheap)).le))
  have grow (n : ℕ) (B : SigmaSublocale X) (le : B ≤ A) (nz : B ≠ ⊥) :
      n * r ≤ (μ.outerSub B).toReal := by
    induction n generalizing B with
    | zero => simp
    | succ n ih =>
      have notAtom : ¬ IsAtom B := by
        intro h
        have e := lower B le nz
        rw [atoms B le h, ENNReal.toReal_zero] at e
        exact hr.not_ge e
      obtain ⟨D, lt, dn⟩ : ∃ D < B, D ≠ ⊥ := by
        by_contra! h
        exact notAtom ⟨nz, h⟩
      have fail := lt.not_ge
      rw [isFitted_le_iff fit] at fail
      push Not at fail
      obtain ⟨U, du, bu⟩ := fail
      let E := B ⊓ closedSub U
      have en : E ≠ ⊥ := fun e =>
        bu ((openSub_isCompl_closedSub U).le_left_iff.mpr (disjoint_iff.mpr e))
      have disj : E ⊓ D = ⊥ := bot_unique
        ((inf_le_inf (show E ≤ closedSub U from inf_le_right) du).trans
          (closedSub_isCompl_openSub U).inf_eq_bot.le)
      rw [Nat.cast_succ, add_mul, one_mul]
      refine (add_le_add (ih E (inf_le_left.trans le) en)
        (lower D (lt.le.trans le) dn)).trans ?_
      rw [← ENNReal.toReal_add (μ.mass_finite E) (μ.mass_finite D),
        μ.outerSub_modular fit, disj, μ.outerSub_bot, add_zero]
      exact ENNReal.toReal_mono (μ.mass_finite _) (μ.outerSub_mono (sup_le inf_le_left lt.le))
  obtain ⟨n, hn⟩ := exists_nat_gt ((μ.outerSub A).toReal / r)
  exact (div_lt_iff₀ hr |>.mp hn).not_ge (grow n A le_rfl ne)

/-- Cheap open hits on a basis force the smallest dense part to be null. -/
theorem clear_null_of_atoms (basis : SigmaFrame.HasCountableBasis X) (fit : IsFitted X)
    (u : X) (atoms : ∀ P ≤ clearCongr (SigmaIdeal.principal u),
      IsAtom P → μ.outerSub P = 0) :
    μ.outerSub (clearCongr (SigmaIdeal.principal u)) = 0 := by
  by_contra bad
  obtain ⟨b, hb⟩ := basis
  let C := clearCongr (SigmaIdeal.principal u)
  let T (i : ℕ) := C ⊓ openSub (b i)
  have pick (i : ℕ) (r : ℝ) (hr : 0 < r) :
      ∃ V, (μ V).toReal < r ∧ (¬ b i ≤ u → T i ⊓ openSub V ≠ ⊥) := by
    by_cases le : b i ≤ u
    · exact ⟨⊥, by simpa only [μ.map_bot, ENNReal.toReal_zero], fun h => (h le).elim⟩
    have nz : T i ≠ ⊥ := by
      intro e
      have h : (T i).rel ⊥ ⊤ := by rw [e]; trivial
      rw [show T i = C ⊓ openSub (b i) from rfl, openSub_inf_rel', bot_inf_eq, top_inf_eq] at h
      exact le ((clearCongr_rel_bot _ _).mp h)
    obtain ⟨V, cost, hit⟩ := μ.small_part fit nz
      (fun P sub => atoms P (sub.trans inf_le_left)) hr
    exact ⟨V, cost, fun _ => hit⟩
  obtain ⟨U, cheap, hit⟩ := ObservationFiltration.small_union (μ := μ)
    (ENNReal.toReal_pos bad (μ.mass_finite C))
    (fun i V => ¬ b i ≤ u → T i ⊓ openSub V ≠ ⊥) pick
  apply cheap.not_ge
  apply ENNReal.toReal_mono (μ.measure_ne_top _)
  apply μ.outerSub_le_of_le
  apply (clear_principal_le_iff _ _).mpr
  intro a ha
  apply hb
  intro i hi
  by_contra hn
  obtain ⟨V, vu, hv⟩ := hit i
  apply hv hn
  have eq : u ⊓ U = (u ⊔ a) ⊓ U := ha
  have le : b i ⊓ V ≤ u :=
    (inf_le_inf (hi.trans le_sup_right) vu).trans (eq.ge.trans inf_le_left)
  rw [show T i = C ⊓ openSub (b i) from rfl, inf_assoc, ← openSub_inf]
  exact bot_unique ((inf_le_inf (clearCongr_le_generalizedClosed _) (openSub_mono le)).trans
    (by rw [generalizedClosed_principal]; exact (closedSub_isCompl_openSub _).inf_eq_bot.le))

/-- The interval reconstructed from the null order consists exactly
of the sublocales containing no positive sublocale atom. -/
theorem le_join_null_iff (basis : SigmaFrame.HasCountableBasis X) (fit : IsFitted X)
    (A : SigmaSublocale X) :
    A ≤ SupSet.sSup μ.nullPieces ↔ ∀ P ≤ A, IsAtom P → μ.outerSub P = 0 := by
  constructor
  · intro le P sub atom
    obtain ⟨u, hu, ne⟩ : ∃ u, clearCongr (SigmaIdeal.principal u) ≤ P ∧
        ¬ clearCongr (SigmaIdeal.principal u) ≤ ⊥ := by
      by_contra! h
      exact atom.ne_bot (bot_unique (le_of_clear_principal_le basis h))
    have eq := hu.eq_or_lt.resolve_right (fun lt => ne (atom.lt_iff.mp lt).le)
    obtain ⟨T, incl, ct, cov⟩ := clear_principal_countable basis u μ.nullPieces
      (hu.trans (sub.trans le))
    exact μ.nullPieces_lower (eq.ge.trans cov) (μ.nullPieces_closed T incl ct)
  intro atoms
  apply le_of_clear_principal_le basis
  intro u le
  exact SigmaSublocale.le_sSup (μ.clear_null_of_atoms basis fit u
    (fun P sub => atoms P (sub.trans le)))

theorem null_cover_iff_atoms (basis : SigmaFrame.HasCountableBasis X) (fit : IsFitted X) :
    SupSet.sSup μ.nullPieces = ⊤ ↔ ∀ P, IsAtom P → μ.outerSub P = 0 := by
  rw [← top_le_iff, μ.le_join_null_iff basis fit]
  simp

end SigmaValuation
