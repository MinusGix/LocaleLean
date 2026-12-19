/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LogicJoins

/-! # Recognizing the task nuclei of measured observers

Only binary menus with an old second alternative are needed to
recover reports. This gives two independent tests on arbitrary
nuclei, plus the separation test for fittedness.
-/

namespace LocaleLean.Integration.EventTask
open SigmaValuation SigmaCompleteLattice Conditioning TailLaw ReportFamily
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

def binaryMenu {B : Type u} [SigmaFrame B] (A C : B) : LowerSet B :=
  ⟨either A C, either_lower A C⟩

/-- A report A must support the first answer whenever the second
alternative is an old report covering the rest. -/
def candidates (fit : IsFitted X) (n : Nucleus (LowerSet (Hull μ fit))) :
    Set (Hull μ fit) :=
  {A | ∀ U, A ⊔ embed μ fit U = ⊤ → n (binaryMenu A (embed μ fit U)) = ⊤}


variable {n m : Nucleus (LowerSet (Hull μ fit))}

theorem candidates_mono (le : n ≤ m) : candidates fit n ⊆ candidates fit m :=
  fun _ a U cov => top_unique ((a U cov).ge.trans (le _))

theorem candidates_range {Y : Type u} [SigmaFrame Y] (t : Y →σ H)
    (old : Set.range J ⊆ Set.range t) :
    candidates fit (taskNucleus t) = Set.range t := by
  have fam : ReportFamily J (Set.range t) := by
    refine ⟨fun U => old (Set.mem_range_self U), ?_, ?_⟩
    · rintro _ _ ⟨U, rfl⟩ ⟨V, rfl⟩
      exact ⟨_, t.map_inf U V⟩
    intro W h
    choose V eq using h
    exact ⟨σSup V, by rw [t.map_σSup, funext eq]⟩
  ext A
  constructor
  · intro tests
    obtain ⟨V, eq⟩ := (relative_binary_old t fam rfl A ⊤).mp (by
      intro U cov
      exact (tests U cov).ge (show (⊤ : H) ∈ (⊤ : LowerSet H) from trivial))
    rw [inf_top_eq, inf_top_eq] at eq
    exact ⟨V, eq.symm⟩
  intro a U cov
  have ok := (solves_iff_top t _).mp (either_solves cov a (fam.old U))
  exact top_unique fun _ _ => saturate_lower t (either_lower _ _) le_top ok

theorem candidates_logic (S : Observer μ fit) : candidates fit (logic S) = S.val := by
  obtain ⟨Y, _, t, _, e⟩ := report_range fit (S.property.family fit)
  rw [logic_eq S t e, candidates_range t (show Set.range J ⊆ Set.range t by
    rw [e]; exact S.property.1), e]

theorem candidates_relative (S : Observer μ fit) {Y : Type u} [SigmaFrame Y]
    (t : Y →σ H) (e : Set.range t = S.val) (P : LowerSet H) :
    candidates fit (logic S ⊔ Nucleus.open P) = traces t P := by
  ext A
  simp only [candidates, Set.mem_ofPred_eq, ← Nucleus.open_le_iff, Nucleus.le_sup_open_iff]
  constructor
  · intro h D d
    refine (relative_binary_old t (S.property.family fit) e A D).mp fun U cov => ?_
    have full : Nucleus.open (binaryMenu A (J U)) (binaryMenu A (J U)) = ⊤ := himp_self
    have test := h U cov (binaryMenu A (J U))
    rw [full, top_inf_eq, logic_eq S t e] at test
    exact test d
  intro tr U cov Q D ds
  obtain ⟨x, y⟩ := ds
  let L := binaryMenu A (J U)
  have test : D ∈ logic S L := by
    rw [logic_eq S t e]
    exact (relative_binary_old t (S.property.family fit) e A D).mpr (tr D y) U cov
  have inc : Nucleus.open L Q ⊓ L ≤ Q := by
    rw [Nucleus.open_apply, himp_inf_self]
    exact inf_le_left
  have le := (logic S).monotone inc
  rw [(logic S).map_inf] at le
  exact le ⟨(logic S).le_apply x, test⟩

theorem candidates_request (P : LowerSet H) : candidates fit (request fit P) = traces J P := by
  rw [request, ← logic_bottom]
  exact candidates_relative _ J (Observer.bottom_reports fit).symm P

/-- Require a listed family of candidate reports to certify a member
on its own union. -/
def AcceptsCovers (fit : IsFitted X) (n : Nucleus (LowerSet (Hull μ fit))) : Prop :=
  ∀ W : ℕ → Hull μ fit, (∀ i, W i ∈ candidates fit n) → σSup W ∈ n (oneMember W)

/-- Regions which cannot capture any part of E by a single test
from S relative to D. -/
def misses {B : Type u} [SigmaFrame B] (S : Set B) (D E : B) : LowerSet B :=
  ⟨{F | ∀ A ∈ S, A ⊓ D ≤ F → A ⊓ E = ⊥},
    fun _ _ le h A a sub => h A a (sub.trans le)⟩

/-- There must be no relative success if a positive part cannot be
reached by any candidate. Only two events index these obstructions. -/
def DetectsFailure (fit : IsFitted X) (n : Nucleus (LowerSet (Hull μ fit))) : Prop :=
  n ⊥ = ⊥ ∧ ∀ D E, E ≤ D → E ≠ ⊥ → D ∉ n (misses (candidates fit n) D E)

theorem candidate_old (old : taskNucleus J ≤ n) (U) : J U ∈ candidates fit n := by
  rw [← logic_bottom] at old
  apply candidates_mono old
  rw [candidates_logic, Observer.bottom_reports]
  exact Set.mem_range_self _

theorem candidate_inf {A B : H} (a : A ∈ candidates fit n) (b : B ∈ candidates fit n) :
    A ⊓ B ∈ candidates fit n := by
  intro U cov
  rw [sup_inf_right, inf_eq_top_iff] at cov
  have le : binaryMenu A (J U) ⊓ binaryMenu B (J U) ≤ binaryMenu (A ⊓ B) (J U) := by
    rintro W ⟨l | r, k | s⟩
    · exact .inl (le_inf l k)
    · exact .inr s
    · exact .inr r
    exact .inr r
  apply top_unique
  refine le_trans ?_ (n.monotone le)
  rw [n.map_inf, a U cov.1, b U cov.2, inf_top_eq]

theorem AcceptsCovers.lift (h : AcceptsCovers fit n) {P : LowerSet H} {D : H}
    {W : ℕ → H} (cov : D ≤ σSup W) (ok : ∀ i, W i ∈ candidates fit n ∧ W i ⊓ D ∈ P) :
    D ∈ n P := by
  let L : LowerSet H := ⟨Set.Iic D, IsLowerSet.Iic D⟩
  have le : oneMember W ⊓ L ≤ P := by
    rintro F ⟨⟨i, sub⟩, l⟩
    exact P.lower (le_inf sub l) (ok i).2
  have bound := n.monotone le
  rw [n.map_inf] at bound
  exact bound ⟨(n _).lower cov (h W fun i => (ok i).1), n.le_apply (show D ∈ L from (le_refl D))⟩

theorem AcceptsCovers.family (h : AcceptsCovers fit n) (old : taskNucleus J ≤ n) :
    ReportFamily J (candidates fit n) := by
  refine ⟨candidate_old old, fun a b => candidate_inf a b, fun W ok U cov => ?_⟩
  let R : ℕ → H
    | 0 => J U
    | i+1 => W i
  have full : ⊤ ≤ σSup R := cov.ge.trans (sup_le
    (σSup_le _ _ fun i => le_σSup R (i+1)) (le_σSup R 0))
  apply top_unique
  intro D _
  apply h.lift (le_top.trans full)
  rintro (_ | i)
  · exact ⟨candidate_old old _, .inr inf_le_left⟩
  exact ⟨ok i, .inl (inf_le_left.trans (le_σSup W i))⟩

theorem DetectsFailure.cover (h : DetectsFailure fit n)
    (old : taskNucleus J ≤ n) {P : LowerSet H} {D : H} (d : D ∈ n P) :
    ∃ W : ℕ → H, D ≤ σSup W ∧ ∀ i, W i ∈ candidates fit n ∧ W i ⊓ D ∈ P := by
  have bot : ⊥ ∈ P := by
    by_contra bad
    have zero : P = ⊥ := bot_unique fun _ a => (bad (P.lower bot_le a)).elim
    rw [zero, h.1] at d
    exact d
  let T := {A | A ∈ candidates fit n ∧ A ⊓ D ∈ P}
  obtain ⟨V, good, max⟩ := countable_join (faithful μ fit) T
  have le : D ≤ σSup V := by
    obtain ⟨K, c⟩ := (hull_boolean fit).exists_isCompl (σSup V)
    apply c.symm.disjoint_left_iff.mp
    apply disjoint_iff.mpr
    by_contra hit
    apply h.2 D _ inf_le_left hit
    apply n.monotone (show P ≤ misses (candidates fit n) D (D ⊓ K) from ?_) d
    intro F a A m sub
    exact bot_unique ((le_inf (inf_le_left.trans (max A ⟨m, P.lower sub a⟩))
      (inf_le_right.trans inf_le_right)).trans c.inf_eq_bot.le)
  refine ⟨V, le, fun i => ?_⟩
  rcases good i with g | zero
  · exact g
  rw [zero]
  exact ⟨by simpa only [SigmaFrameHom.map_bot] using candidate_old old ⊥,
    by rw [bot_inf_eq]; exact bot⟩

theorem logic_accepts (S : Observer μ fit) : AcceptsCovers fit (logic S) := by
  intro W good
  rw [candidates_logic] at good
  exact (logic_iff S _ _).mpr
    ⟨W, le_rfl, fun i => ⟨good i, i, inf_le_left⟩⟩

theorem logic_detects (S : Observer μ fit) : DetectsFailure fit (logic S) := by
  constructor
  · apply bot_unique
    intro D d
    obtain ⟨_, _, ok⟩ := (logic_iff S _ _).mp d
    exact (ok 0).2
  intro D E sub pos d
  rw [candidates_logic] at d
  obtain ⟨W, cov, ok⟩ := (logic_iff S _ _).mp d
  apply pos
  rw [← inf_eq_right.mpr (sub.trans cov), SigmaFrame.σSup_inf_eq]
  exact bot_unique (σSup_le _ _ fun i => ((ok i).2 _ (ok i).1 le_rfl).le)

/-- Together the cover and failure tests identify a σ-frame of
reports and recover the entire nucleus from its binary outcomes. -/
theorem reconstruct (old : taskNucleus J ≤ n) (accept : AcceptsCovers fit n)
    (detect : DetectsFailure fit n) (P : LowerSet H) (D : H) :
    D ∈ n P ↔ ∃ W : ℕ → H, D ≤ σSup W ∧ ∀ i, W i ∈ candidates fit n ∧ W i ⊓ D ∈ P :=
  ⟨detect.cover old, fun ⟨_, cov, ok⟩ => accept.lift cov ok⟩

/-- Recognition uses only the old reports, specified tests on the
nucleus and the separation condition on the recovered events. -/
theorem representable_iff (old : taskNucleus J ≤ n) :
    (∃ S : Observer μ fit, logic S = n) ↔
      AcceptsCovers fit n ∧ DetectsFailure fit n ∧
        ∀ A ∈ candidates fit n, SeparatesAt (candidates fit n) A := by
  constructor
  · rintro ⟨S, rfl⟩
    rw [candidates_logic]
    exact ⟨logic_accepts S, logic_detects S, fun _ a => S.property.separatesAt fit a⟩
  rintro ⟨acc, det, sep⟩
  have ref := Refinement.of_separates fit (acc.family old)
    (fun A Z a _ bad => sep A a Z bad)
  let S : Observer μ fit := ⟨_, ref⟩
  refine ⟨S, ?_⟩
  ext P D
  exact (logic_iff S P D).trans (reconstruct old acc det P D).symm

theorem sup_open_apply {L : Type*} [Order.Frame L] (j : Nucleus L) (p q : L) :
    (j ⊔ Nucleus.open p) q = p ⇨ j q := by
  let r := p ⇨ j q
  have jr : j r ≤ r := by
    apply le_himp_iff.mpr
    have le : r ⊓ p ≤ j q := by unfold r; rw [himp_inf_self]; exact inf_le_left
    exact (inf_le_inf_left (j r) j.le_apply).trans (by
      rw [← j.map_inf]
      exact (j.monotone le).trans (j.idempotent _).le)
  have op : Nucleus.open p r ≤ r := by
    rw [Nucleus.open_apply]
    apply le_himp_iff.mpr
    rw [himp_inf_self]
    exact (le_himp_iff.mp (le_rfl : r ≤ p ⇨ j q))
  refine le_antisymm (((j ⊔ Nucleus.open p).monotone (show q ≤ r from
    le_himp_iff.mpr (inf_le_left.trans j.le_apply))).trans (Nucleus.sup_fixed jr op)) ?_
  let k := j ⊔ Nucleus.open p
  have hi : Nucleus.open p ≤ k := le_sup_right
  have lo : j ≤ k := le_sup_left
  exact (hi (j q)).trans ((k.monotone (lo q)).trans (k.idempotent q).le)

/-- Open requests automatically recognize covers by their candidates. -/
theorem request_accepts (P : LowerSet H) : AcceptsCovers fit (request fit P) := by
  intro W good
  rw [candidates_request] at good
  rw [request, sup_open_apply]
  let L : LowerSet H := ⟨Set.Iic (σSup W), IsLowerSet.Iic _⟩
  suffices L ≤ P ⇨ taskNucleus J (oneMember W) from this (le_refl (σSup W))
  apply le_himp_iff.mpr
  rintro D ⟨le, d⟩
  choose U eq using fun i => good i _ d
  refine ⟨U, ?_, fun i => ⟨i, by rw [← eq i]; exact inf_le_left⟩⟩
  have e : σSup W ⊓ D = J (σSup U) ⊓ D := by
    rw [SigmaFrame.σSup_inf_eq, (J).map_σSup, SigmaFrame.σSup_inf_eq, funext eq]
  exact (inf_eq_right.mpr le).ge.trans (e.le.trans inf_le_left)

theorem detects_of_upper {Y : Type u} [SigmaFrame Y] (t : Y →σ H)
    (incl : Set.range t ⊆ candidates fit n) (le : n ≤ taskNucleus t) :
    DetectsFailure fit n := by
  constructor
  · apply bot_unique
    intro D d
    obtain ⟨_, _, ok⟩ := le _ d
    exact ok 0
  intro D E sub nz d
  obtain ⟨U, cov, ok⟩ := le _ d
  apply nz
  rw [← inf_eq_right.mpr (sub.trans cov), t.map_σSup, SigmaFrame.σSup_inf_eq]
  exact bot_unique (σSup_le _ _ fun i =>
    ((ok i) _ (incl (Set.mem_range_self (U i))) le_rfl).le)

theorem request_detects_iff (P : LowerSet H) :
    DetectsFailure fit (request fit P) ↔ Solves P (traces J P) := by
  constructor
  · intro h
    have full : request fit P P = ⊤ := Nucleus.open_le_iff.mp le_sup_right
    obtain ⟨W, cov, good⟩ := h.cover le_sup_left (D := ⊤) (P := P)
      (by rw [full]; trivial)
    rw [candidates_request] at good
    exact ⟨W, top_unique cov, fun i => ⟨(good i).1, by
      change W i ∈ P
      simpa only [inf_top_eq] using (good i).2⟩⟩
  intro sol
  obtain ⟨Y, _, t, _, e⟩ := report_range fit (trace_family J P)
  apply detects_of_upper t (by rw [candidates_request, e])
  apply sup_le
  · apply nucleus_le
    rw [e]
    rintro _ ⟨V, rfl⟩
    exact (trace_family J P).old V
  apply Nucleus.open_le_iff.mpr
  rw [← e] at sol
  have top := (solves_iff_top t _).mp sol
  exact top_unique fun _ _ => (saturate_lower t P.lower) le_top top

/-- Priority resolution passes every binary test with an old second
alternative, even when it does not give full observation. -/
theorem candidates_resolution :
    candidates fit (resolution J) = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro A U cov
  apply top_unique
  intro D _
  refine ⟨.inl bot_le, fun E _ ne => ?_⟩
  by_cases e : J U ⊓ E = ⊥
  · refine ⟨⊤, ?_⟩
    rw [(J).map_top, top_inf_eq]
    have le : E ≤ A := by
      rw [← top_inf_eq E, ← cov, inf_sup_right, e, sup_bot_eq]
      exact inf_le_left
    exact ⟨ne, .inl le⟩
  exact ⟨U, e, .inr inf_le_left⟩

theorem resolution_detects : DetectsFailure fit (resolution J) :=
  detects_of_upper SigmaFrameHom.id (by rw [candidates_resolution]; exact Set.subset_univ _)
    (resolution_le_full J (faithful μ fit) (hull_boolean fit))

theorem resolution_accepts_iff : AcceptsCovers fit (resolution J) ↔ FullPieces J := by
  rw [← resolution_representable_iff]
  constructor
  · intro ok
    suffices ∃ S : Observer μ fit, logic S = resolution J from
      this.imp fun _ e => e.symm
    apply (representable_iff (task_le_resolution J)).mpr
    refine ⟨ok, resolution_detects, ?_⟩
    rw [candidates_resolution]
    exact fun _ a => (full (μ := μ) fit).separatesAt fit a
  rintro ⟨S, e⟩
  rw [e]
  exact logic_accepts S

end
end LocaleLean.Integration.EventTask
