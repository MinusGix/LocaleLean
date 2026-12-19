/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ObservationInterior
import LocaleLean.Integration.Product

/-! # Which interiors on a probability algebra come from random locales?

Two conditions on events suffice. Every nonzero event must contain a
nonzero closed part, and the fixed events must satisfy relative separation.
The reconstructed valuation is already faithful, and its full refinement
recovers the given algebra over the fixed events.
-/

namespace LocaleLean.Integration.Conditioning
open SigmaCompleteLattice SigmaValuation
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {B X : Type u} [SigmaFrame B] [SigmaFrame X]

/-- The finite-meet preserving interior of an interior algebra. -/
structure ObservationInterior (B : Type u) [SigmaFrame B] where
  box : B → B
  le : ∀ A, box A ≤ A
  idem : ∀ A, box (box A) = box A
  top : box ⊤ = ⊤
  inf : ∀ A D, box (A ⊓ D) = box A ⊓ box D

variable {ν : SigmaValuation B} {μ : SigmaValuation X}

def Presentation.observation (p : Presentation μ ν) : ObservationInterior B :=
  ⟨p.interior, p.interior_le, p.interior_idem, p.interior_top, p.interior_inf⟩

namespace ObservationInterior
variable (I : ObservationInterior B)

theorem mono : Monotone I.box := by
  intro A D h
  rw [← inf_eq_left, ← I.inf, inf_eq_left.mpr h]

theorem greatest {U A : B} (hu : I.box U = U) (h : U ≤ A) : U ≤ I.box A :=
  hu.ge.trans (I.mono h)

theorem fixed_join (f : ℕ → B) (hf : ∀ n, I.box (f n) = f n) :
    I.box (σSup f) = σSup f :=
  le_antisymm (I.le _) (σSup_le _ _ fun n => I.greatest (hf n) (le_σSup f n))

/-- The fixed events are the reports. -/
def Reports := {A : B // I.box A = A}

instance : PartialOrder I.Reports :=
  inferInstanceAs (PartialOrder {A : B // I.box A = A})

instance : SigmaFrame I.Reports where
  inf A D := ⟨A.val ⊓ D.val, by rw [I.inf, A.property, D.property]⟩
  sup A D := ⟨A.val ⊔ D.val, le_antisymm (I.le _)
    (sup_le (I.greatest A.property le_sup_left) (I.greatest D.property le_sup_right))⟩
  top := ⟨⊤, I.top⟩
  bot := ⟨⊥, bot_unique (I.le _)⟩
  inf_le_left A D := inf_le_left (a := A.val) (b := D.val)
  inf_le_right A D := inf_le_right (a := A.val) (b := D.val)
  le_inf _ _ _ h k := le_inf h k
  le_sup_left A D := le_sup_left (a := A.val) (b := D.val)
  le_sup_right A D := le_sup_right (a := A.val) (b := D.val)
  sup_le _ _ _ h k := sup_le h k
  le_top A := le_top (a := A.val)
  bot_le A := bot_le (a := A.val)
  σSup f := ⟨σSup fun n => (f n).val, I.fixed_join _ fun n => (f n).property⟩
  le_σSup f n := le_σSup (fun j => (f j).val) n
  σSup_le f A h := σSup_le (fun n => (f n).val) A.val h
  inf_σSup_le A f := SigmaFrame.inf_σSup_le A.val (fun n => (f n).val)

def incl : I.Reports →σ B where
  toFun A := A.val
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_top' := rfl
  map_σSup' _ := rfl

def law (ν : SigmaValuation B) : SigmaValuation I.Reports := ν.map I.incl

instance [IsFiniteValuation ν] : IsFiniteValuation (I.law ν) := ⟨ν.measure_ne_top ⊤⟩

instance [IsProbabilityValuation ν] : IsProbabilityValuation (I.law ν) :=
  ⟨IsProbabilityValuation.measure_top (μ := ν)⟩

theorem faithful (hν : Random.IsFaithful ν) : Random.IsFaithful (I.law ν) :=
  fun _ _ le e => Subtype.ext (hν _ _ le e)

/-- The closed elements are order dense, expressed without a chosen complement. -/
def ClosedDense : Prop :=
  ∀ A : B, A ≠ ⊥ → ∃ U F, I.box U = U ∧ IsCompl U F ∧ F ≠ ⊥ ∧ F ≤ A

/-- Relative separation expressed solely with Boolean events and the box. -/
def RelativeSeparation : Prop :=
  ∀ A B, I.box A = A → I.box B = B → ¬ A ≤ B →
    ∃ C D, I.box C = C ∧ I.box D = D ∧ A ⊔ C = ⊤ ∧ ¬ D ≤ B ∧ D ⊓ C ≤ B

theorem separates_iff : I.RelativeSeparation ↔ Separates I.Reports := by
  constructor
  · intro h A B bad
    obtain ⟨C, D, hc, hd, ht, out, sub⟩ := h _ _ A.property B.property bad
    exact ⟨⟨C, hc⟩, ⟨D, hd⟩, Subtype.ext ht, out, sub⟩
  intro h A B ha hb bad
  obtain ⟨C, D, ht, out, sub⟩ := h ⟨A, ha⟩ ⟨B, hb⟩ bad
  exact ⟨_, _, C.property, D.property, congrArg I.incl ht, out, sub⟩

theorem fitted (hν : Random.IsFaithful ν) (sep : I.RelativeSeparation) : IsFitted I.Reports :=
  fitted_of_separates (I.faithful hν) (I.separates_iff.mp sep)

theorem relativeSeparation_iff (hν : Random.IsFaithful ν) :
    I.RelativeSeparation ↔ IsFitted I.Reports :=
  ⟨I.fitted hν, fun h => I.separates_iff.mpr (separates_of_fitted h)⟩

theorem ran_eq_top [IsFiniteValuation ν] (hν : Random.IsFaithful ν)
    (sep : I.RelativeSeparation) : Random.ran (I.law ν) = ⊤ :=
  (Random.ran_eq_top_iff _ (I.fitted hν sep)).mpr (I.faithful hν)

/-- For a faithful law, closed order density is precisely join-generation
by closed events. Countably many closed events always suffice. -/
theorem closedDense_iff (hν : Random.IsFaithful ν) (hc : ComplementedLattice B) :
    I.ClosedDense ↔ ∀ A, ∃ U F : ℕ → B,
      (∀ n, I.box (U n) = U n ∧ IsCompl (U n) (F n)) ∧ σSup F = A := by
  constructor
  · intro dense A
    let S := {F | F ≤ A ∧ ∃ U, I.box U = U ∧ IsCompl U F}
    obtain ⟨F, hf, max⟩ := countable_join hν S
    have mem (n) : F n ∈ S := by
      rcases hf n with h | h
      · exact h
      rw [h]
      exact ⟨bot_le, ⊤, I.top, isCompl_top_bot⟩
    choose U hu using fun n => (mem n).2
    refine ⟨U, F, hu, le_antisymm (σSup_le _ _ fun n => (mem n).1) ?_⟩
    by_contra bad
    obtain ⟨E, ce⟩ := hc.exists_isCompl (σSup F)
    have ne : A ⊓ E ≠ ⊥ := by
      intro e
      apply bad
      calc
        A = A ⊓ (σSup F ⊔ E) := by rw [ce.sup_eq_top, inf_top_eq]
        _ ≤ σSup F := by rw [inf_sup_left, e, sup_bot_eq]; exact inf_le_right
    obtain ⟨V, G, hv, c, hg, le⟩ := dense _ ne
    have sub := max G ⟨le.trans inf_le_left, V, hv, c⟩
    exact hg (bot_unique ((le_inf sub (le.trans inf_le_right)).trans ce.inf_eq_bot.le))
  intro h A ne
  obtain ⟨U, F, hf, rfl⟩ := h A
  obtain ⟨n, hn⟩ : ∃ n, F n ≠ ⊥ := by
    by_contra! zero
    exact ne (bot_unique (σSup_le _ _ fun n => (zero n).le))
  exact ⟨_, _, (hf n).1, (hf n).2, hn, le_σSup F n⟩

/-- Closed density suffices for generation, even without relative separation. -/
def presentation (hν : Random.IsFaithful ν) (hc : ComplementedLattice B)
    (dense : I.ClosedDense) : Presentation (I.law ν) ν where
  map := I.incl
  mass _ := rfl
  faithful := hν
  boolean := hc
  generates P old comp join A := by
    obtain ⟨U, F, h, rfl⟩ := (I.closedDense_iff hν hc).mp dense A
    exact join F fun n => comp _ _ (h n).2 (old ⟨U n, (h n).1⟩)

variable (hν : Random.IsFaithful ν) (hc : ComplementedLattice B)
  (dense : I.ClosedDense) (sep : I.RelativeSeparation)

theorem roundtrip : (I.presentation hν hc dense).interior = I.box := by
  let p := I.presentation hν hc dense
  funext A
  apply le_antisymm
  · obtain ⟨U, e⟩ := p.interior_mem A
    exact I.greatest (e ▸ (show I.box (p.map U) = p.map U from U.property)) (p.interior_le A)
  exact p.le_interior ⟨⟨_, I.idem A⟩, rfl⟩ (I.le A)

variable [IsFiniteValuation ν]

/-- No choices of outcome space or topology are inputs to the reconstruction. -/
def fullEquiv : Full (I.law ν) (I.fitted hν sep) ≃o B :=
  (I.presentation hν hc dense).equiv _

@[simp] theorem fullEquiv_step (U : I.Reports) :
    I.fullEquiv hν hc dense sep (step (I.law ν) _ U) = I.incl U :=
  (I.presentation hν hc dense).comparison_step _ U

@[simp] theorem fullEquiv_mass (A) :
    ν (I.fullEquiv hν hc dense sep A) = fullLaw (I.law ν) (I.fitted hν sep) A :=
  (I.presentation hν hc dense).comparison_mass _ A

/-- An interior arises from a fitted base if its report classes, after
identifying null differences, give precisely this operator in the generated
algebra. The witnessing base may itself have nontrivial null differences. -/
def Arises (ν : SigmaValuation B) : Prop :=
  ∃ (X : Type u) (_ : SigmaFrame X) (μ : SigmaValuation X),
    IsFiniteValuation μ ∧ IsFitted X ∧ ∃ p : Presentation μ ν, p.interior = I.box

end ObservationInterior

namespace Presentation
variable (p : Presentation μ ν) [IsFiniteValuation μ] (fit : IsFitted X)

include fit in
theorem relative_separation : p.observation.RelativeSeparation := by
  let q := p.random fit
  have fixed (A) : p.observation.box A = A ↔ A ∈ q.marking := by
    rw [show q.marking = p.marking from p.random_marking fit]
    exact p.interior_eq_iff
  have faithful := Random.quotientValuation_faithful μ fit
  intro A B ha hb bad
  obtain ⟨a, rfl⟩ := (fixed A).mp ha
  obtain ⟨b, rfl⟩ := (fixed B).mp hb
  obtain ⟨c, d, ht, out, sub⟩ := separates_of_fitted
    (fitted_quotient fit (Random.ran μ)) a b (fun h => bad (q.map.monotone h))
  exact ⟨_, _, (fixed _).mpr ⟨c, rfl⟩, (fixed _).mpr ⟨d, rfl⟩,
    by rw [← q.map.map_sup, ht, q.map.map_top],
    fun h => out ((q.map_le_iff faithful).mp h), by rw [← map_inf]; exact q.map.monotone sub⟩

include fit in
theorem closed_dense [IsFiniteValuation ν] : p.observation.ClosedDense := by
  intro A ne
  obtain ⟨W, rfl⟩ := (p.comparison_bijective fit).surjective A
  obtain ⟨U, V, h, rfl⟩ := (space_covers fit (SignedLayer.event μ)).normal_form
    (law_faithful fit _) (step_decides μ fit) W
  rw [SigmaFrameHom.map_σSup] at ne ⊢
  obtain ⟨n, hn⟩ : ∃ n, p.comparison fit (V n) ≠ ⊥ := by
    by_contra! zero
    exact ne (bot_unique (σSup_le _ _ fun n => (zero n).le))
  have c := map_compl_pair (p.comparison fit) (h n)
  rw [p.comparison_step] at c
  exact ⟨_, _, p.interior_eq_iff.mpr ⟨U n, rfl⟩, c, hn, le_σSup (fun i => p.comparison fit (V i)) n⟩

end Presentation

namespace ObservationInterior
variable (I : ObservationInterior B) [IsFiniteValuation ν]

/-- Intrinsic characterization on any faithful finite Boolean probability
or measure algebra. Only the event order and the operator occur on the right. -/
theorem arises_iff (hν : Random.IsFaithful ν) (hc : ComplementedLattice B) :
    I.Arises ν ↔ I.ClosedDense ∧ I.RelativeSeparation := by
  constructor
  · rintro ⟨X, frame, μ, fin, fit, p, eq⟩
    have e : p.observation = I := by
      cases I
      unfold Presentation.observation
      cases eq
      rfl
    rw [← e]
    exact ⟨p.closed_dense fit, p.relative_separation fit⟩
  rintro ⟨dense, sep⟩
  exact ⟨I.Reports, inferInstance, I.law ν, inferInstance, I.fitted hν sep,
    I.presentation hν hc dense, I.roundtrip hν hc dense⟩

/-- The same criterion works if the witnessing base must already be
its own random locale. This excludes any hidden spatial assumption. -/
theorem arises_iff_random (hν : Random.IsFaithful ν) (hc : ComplementedLattice B) :
    I.Arises ν ↔ ∃ (X : Type u) (_ : SigmaFrame X) (μ : SigmaValuation X),
      IsFiniteValuation μ ∧ IsFitted X ∧ Random.ran μ = ⊤ ∧
        ∃ p : Presentation μ ν, p.interior = I.box := by
  constructor
  · intro h
    obtain ⟨dense, sep⟩ := (I.arises_iff hν hc).mp h
    exact ⟨I.Reports, inferInstance, I.law ν, inferInstance, I.fitted hν sep,
      I.ran_eq_top hν sep, I.presentation hν hc dense, I.roundtrip hν hc dense⟩
  rintro ⟨X, frame, μ, fin, fit, _, p, e⟩
  exact ⟨X, frame, μ, fin, fit, p, e⟩

end ObservationInterior
end
end LocaleLean.Integration.Conditioning
