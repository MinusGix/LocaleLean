/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FaithfulRegions
import LocaleLean.Integration.ObservableFamilies
import LocaleLean.SigmaSublocale.Split

/-! # Recognizing copies of the random coin locale inside itself

A nonempty region is a copy of the whole measured logic after conditioning
exactly when it has no nonempty relatively complemented null part. The same
test detects when its principal interval is a copy of the whole lattice.
-/

open SigmaSublocale

theorem SigmaFrame.HasCountableBasis.quotient {X : Type*} [SigmaFrame X]
    (b : SigmaFrame.HasCountableBasis X) (Y : SigmaSublocale X) :
    SigmaFrame.HasCountableBasis Y.Quotient := by
  apply b.image (SigmaSublocale.Quotient.mkHom Y)
  intro y
  induction y using SigmaSublocale.Quotient.inductionOn
  rename_i x
  exact ⟨x, rfl⟩

namespace CantorSpace.NullPieces
open SigmaValuation LocaleLean.Integration NoAlarm Random Order
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X

/-- General form for use on a regular part of a possibly nonregular space. -/
theorem normalized_copy {W : Type*} [SigmaFrame W] {μ : SigmaValuation W}
    [μ.IsFiniteValuation] (fit : IsFitted W) (faith : IsFaithful μ)
    (Y : SigmaSublocale W) (ne : Y ≠ ⊥) (h : NoRareFactor Y)
    (b : SigmaFrame.HasCountableBasis W) (g : ClopenGenerated Y.Quotient)
    (atoms : ∀ A : SigmaSublocale Y.Quotient, ¬ IsAtom A) :
    ∃ e : X ≃o Y.Quotient, ∀ u, randomValuation u = conditional μ fit Y (e u) := by
  have : IsProbabilityValuation (conditional μ fit Y) :=
    conditional_probability μ fit Y (positive_of_noRareFactor μ fit Y faith ne h)
  exact ClopenCuts.classification randomValuation_faithful
    (conditional_faithful μ fit Y faith ne h)
    (by rw [IsProbabilityValuation.measure_top, IsProbabilityValuation.measure_top])
    no_atoms atoms random_basis (b.quotient Y) random_clopen_cover g

theorem region_copy {Y : L} (ne : Y ≠ ⊥) (h : NoRareFactor Y) :
    ∃ e : X ≃o Y.Quotient, ∀ u, randomValuation u =
      conditional randomValuation random_fitted Y (e u) :=
  normalized_copy random_fitted randomValuation_faithful Y ne h random_basis
    (ClopenGenerated.quotient random_clopen_cover Y)
    (no_atom_of_coin_map (SigmaSublocale.Quotient.mkHom Y))

theorem complemented_copy {Y : L} (ne : Y ≠ ⊥) (h : IsComplemented Y) :
    Nonempty (X ≃o Y.Quotient) :=
  (region_copy ne (noRareFactor_of_complemented h)).nonempty

/-- A purely lattice-theoretic test for an interval to be a copy of the whole. -/
theorem interval_copy_iff (Y : L) :
    Nonempty (Set.Iic Y ≃o L) ↔ Y ≠ ⊥ ∧ NoRareFactor Y := by
  constructor
  · rintro ⟨e⟩
    let g := (comapOrderIso Y).trans e
    have nz : (⊤ : L) ≠ ⊥ := by
      intro eq
      have z := randomValuation.outerSub_top
      rw [eq, randomValuation.outerSub_bot, IsProbabilityValuation.measure_top] at z
      exact zero_ne_one z
    have fy := Conditioning.fitted_quotient random_fitted Y
    refine ⟨fun eq => nz (e.map_top.symm.trans ((congrArg e (Subtype.ext eq :
      (⊤ : Set.Iic Y) = ⊥)).trans e.map_bot)), ?_⟩
    exact (faithful_exists_iff randomValuation random_fitted Y randomValuation_faithful).mp
      ⟨randomValuation.along random_fitted g, inferInstance,
        (randomValuation.along_faithful_iff random_fitted g fy).mpr randomValuation_faithful⟩
  rintro ⟨ne, h⟩
  obtain ⟨f, _⟩ := region_copy ne h
  exact ⟨(comapOrderIso Y).symm.trans f.sublocales.symm⟩

/-- The internal observable logic, the interval and the conditional copy
all have the same criterion. -/
theorem logic_copy_iff (Y : L) : Nonempty (X ≃o Y.Quotient) ↔ Y ≠ ⊥ ∧ NoRareFactor Y := by
  refine ⟨fun ⟨f⟩ => (interval_copy_iff Y).mp
    ⟨(comapOrderIso Y).symm.trans f.sublocales.symm⟩, ?_⟩
  exact fun h => (region_copy h.1 h.2).nonempty

/-- Every proper nonzero complementary decomposition has two copies as factors. -/
theorem two_copies {Y Z : L} (h : IsCompl Y Z) (ne : Y ≠ ⊥) (nz : Z ≠ ⊥) :
    ∃ e : L ≃o L × L, e Y = (⊤, ⊥) := by
  obtain ⟨f⟩ := complemented_copy ne ⟨Z, h⟩
  obtain ⟨g⟩ := complemented_copy nz ⟨Y, h.symm⟩
  refine ⟨(SigmaSublocale.splitAt h).trans
    (f.sublocales.symm.prodCongr g.sublocales.symm), ?_⟩
  rw [OrderIso.trans_apply, SigmaSublocale.splitAt_left]
  exact Prod.ext f.sublocales.symm.map_top g.sublocales.symm.map_bot


theorem move_pair {A B C D : L} (ab : IsCompl A B) (cd : IsCompl C D)
    (a : A ≠ ⊥) (b : B ≠ ⊥) (c : C ≠ ⊥) (d : D ≠ ⊥) :
    ∃ e : L ≃o L, e A = C ∧ e B = D := by
  obtain ⟨f, hf⟩ := two_copies ab a b
  obtain ⟨g, hg⟩ := two_copies cd c d
  let e := f.trans g.symm
  have eq : e A = C := g.injective (by
    rw [show g (e A) = f A from g.apply_symm_apply _, hf, hg])
  have h := e.isCompl_iff.mp ab
  rw [eq] at h
  exact ⟨e, eq, h.right_unique cd⟩

theorem move {A C : L} (ha : IsComplemented A) (hc : IsComplemented C)
    (a : A ≠ ⊥) (ta : A ≠ ⊤) (c : C ≠ ⊥) (tc : C ≠ ⊤) :
    ∃ e : L ≃o L, e A = C := by
  obtain ⟨B, ab⟩ := ha
  obtain ⟨D, cd⟩ := hc
  obtain ⟨e, eq, _⟩ := move_pair ab cd a (fun h => ta (ab.left_unique (h ▸ isCompl_top_bot)))
    c (fun h => tc (cd.left_unique (h ▸ isCompl_top_bot)))
  exact ⟨e, eq⟩

theorem alarm_closed_not_open (u : X) : closedSub alarm ≠ openSub u := by
  intro eq
  have c := openSub_isCompl_closedSub alarm
  rw [eq] at c
  apply no_complement
  refine ⟨u, IsCompl.of_eq (bot_unique (openSub_le_openSub_iff.mp ?_))
    (top_unique (openSub_le_openSub_iff.mp ?_))⟩
  · rw [openSub_inf, c.inf_eq_bot, openSub_bot]
  rw [openSub_sup, c.sup_eq_top, openSub_top]

theorem alarm_split :
    openSub alarm ≠ ⊥ ∧ openSub alarm ≠ ⊤ ∧ closedSub alarm ≠ ⊥ ∧ closedSub alarm ≠ ⊤ := by
  have nz := (openSub_isCompl_closedSub alarm).symm
  have b : closedSub alarm ≠ ⊥ := fun e => alarm_closed_not_open _ (e.trans openSub_bot.symm)
  have t : closedSub alarm ≠ ⊤ := fun e => alarm_closed_not_open _ (e.trans openSub_top.symm)
  exact ⟨fun h => t (nz.left_unique (h ▸ isCompl_top_bot)),
    fun h => b (nz.left_unique (h ▸ isCompl_bot_top)), b, t⟩

theorem square : Nonempty (L ≃o L × L) := (two_copies (openSub_isCompl_closedSub alarm)
  alarm_split.1 alarm_split.2.2.1).nonempty

open Observable
local notation "B" => BoundedJoinIdeal Piece

/-- The union of the possible families is the complemented part. -/
theorem possible_iff (I : B) :
    (∃ S : Set B, IsFamily S ∧ I ∈ S) ↔ IsComplemented I := by
  obtain ⟨A, rfl⟩ := reconstruction.surjective I
  constructor
  · rintro ⟨S, h, mem⟩
    obtain ⟨e, rfl⟩ := (family_iff_unmeasured S).mp h
    obtain ⟨_, ⟨u, rfl⟩, eq⟩ := mem
    rw [← eq, ← extend_observed]
    exact ⟨_, reconstruction.isCompl_iff.mp ((extend e).isCompl_iff.mp
      (openSub_isCompl_closedSub u))⟩
  rintro ⟨J, h⟩
  obtain ⟨Z, rfl⟩ := reconstruction.surjective J
  have easy (u : X) : ∃ S : Set B, IsFamily S ∧ reconstruction (openSub u) ∈ S :=
    ⟨Set.range observed, (of_iso random_fitted reconstruction).family random_basis
      random_clopen_cover, Set.mem_range_self u⟩
  by_cases b : A = ⊥
  · rw [b, ← openSub_bot]
    exact easy _
  by_cases t : A = ⊤
  · rw [t, ← openSub_top]
    exact easy _
  obtain ⟨e, eq⟩ := move ⟨_, openSub_isCompl_closedSub alarm⟩
    ⟨Z, reconstruction.isCompl_iff.mpr h⟩ alarm_split.1 alarm_split.2.1 b t
  exact ⟨_, (of_iso random_fitted (e.trans reconstruction)).family random_basis
    random_clopen_cover, alarm, congrArg reconstruction eq⟩

/-- Only bottom and top belong to every possible family. -/
theorem necessary_iff (I : B) :
    (∀ S : Set B, IsFamily S → I ∈ S) ↔ I = ⊥ ∨ I = ⊤ := by
  refine ⟨fun h => ?_, fun eq S good => eq.elim (fun e => e.symm ▸ good.bot)
    (fun e => e.symm ▸ good.top)⟩
  have base := (of_iso random_fitted reconstruction).family random_basis random_clopen_cover
  obtain ⟨u, rfl⟩ := h _ base
  change reconstruction (openSub u) = ⊥ ∨ reconstruction (openSub u) = ⊤
  by_cases b : openSub u = ⊥
  · exact .inl (by rw [b, reconstruction.map_bot])
  by_cases t : openSub u = ⊤
  · exact .inr (by rw [t, reconstruction.map_top])
  obtain ⟨e, eq⟩ := move ⟨_, closedSub_isCompl_openSub alarm⟩
    ⟨_, openSub_isCompl_closedSub u⟩ alarm_split.2.2.1 alarm_split.2.2.2 b t
  obtain ⟨v, hv⟩ := h _ ((of_iso random_fitted (e.trans reconstruction)).family
    random_basis random_clopen_cover)
  exact (alarm_closed_not_open v (e.injective (eq.trans (reconstruction.injective hv).symm))).elim

end CantorSpace.NullPieces
