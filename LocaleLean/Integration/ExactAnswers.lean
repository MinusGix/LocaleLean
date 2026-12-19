/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ClosedAnswers
import LocaleLean.Integration.LabelPrice

/-! # Which exact removals are possible for a sufficient label?

For tasks with cofinal old closed answers, every null Gδ enlargement
of the forced obstruction is realized relative to Ran by the first success
in a countable list of closed answers. No basis assumption is needed.
-/

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

/-- A countable part of an arbitrary meet suffices to force one
open condition. Compare the countable-support proof of Lindelöfness
for the dual sublocale frame. -/
theorem countable_meet_below_open {S : Set (SigmaSublocale X)} {U : X}
    (le : sInf S ≤ openSub U) : ∃ T ⊆ S, T.Countable ∧ sInf T ≤ openSub U := by
  have eq : GeneratedRelSet {r | ∃ Y ∈ S, r = Y.rel} U ⊤ :=
    le U ⊤ (show U ⊓ U = ⊤ ⊓ U by simp)
  obtain ⟨rels, sub, ct, gen⟩ := eq.exists_countable
  have : Countable ↥rels := ct.to_subtype
  have ex (r : ↥rels) : ∃ Y ∈ S, r.val = Y.rel := sub r.property
  choose f mem e using ex
  have rel : (sInf (Set.range f)).rel U ⊤ := by
    refine GeneratedRelSet.mono ?_ gen
    intro r h
    exact ⟨_, Set.mem_range_self (⟨r, h⟩ : ↥rels), e ⟨r, h⟩⟩
  refine ⟨Set.range f, by rintro _ ⟨i, rfl⟩; exact mem i, Set.countable_range _, ?_⟩
  intro V W h
  change V ⊓ U = W ⊓ U at h
  let Y := sInf (Set.range f)
  have a (L : X) : Y.rel (L ⊓ U) L := by
    simpa only [inf_top_eq] using Y.inf_congr (Y.refl L) rel
  exact Y.trans (Y.symm (a V)) (h.symm ▸ a W)

/-- Restrict to a countable family while keeping a Gδ bound, also
relative to an arbitrary fixed sublocale R. -/
theorem IsGDelta.countable_meet {S : Set (SigmaSublocale X)} {R Z : SigmaSublocale X}
    (non : S.Nonempty) (g : IsGDelta Z) (le : sInf S ⊓ R ≤ Z) :
    ∃ T : ℕ → SigmaSublocale X, (∀ i, T i ∈ S) ∧ SigmaSublocale.iInf T ⊓ R ≤ Z := by
  obtain ⟨U, rfl⟩ := g
  have bound : sInf (insert R S) ≤ sInf S ⊓ R :=
    le_inf (le_sInf fun _ m => sInf_le (Set.mem_insert_of_mem _ m))
      (sInf_le (Set.mem_insert _ _))
  choose T sub ct small using fun i => countable_meet_below_open
    ((bound.trans le).trans (SigmaSublocale.iInf_le _ i))
  obtain ⟨W, w⟩ := non
  obtain ⟨f, ef⟩ := (((Set.countable_iUnion ct).mono
    (Set.inter_subset_left (t := S))).insert W).exists_eq_range (Set.insert_nonempty _ _)
  have all (i) : f i ∈ S := by
    have m : f i ∈ insert W ((⋃ n, T n) ∩ S) := by rw [ef]; exact Set.mem_range_self i
    rcases Set.mem_insert_iff.mp m with e | h
    · exact e.symm ▸ w
    exact h.2
  refine ⟨f, all, le_iInf _ _ fun n => le_trans ?_ (small n)⟩
  apply le_sInf
  intro Y h
  rcases Set.mem_insert_iff.mp (sub n h) with rfl | a
  · exact inf_le_right
  have m : Y ∈ insert W ((⋃ n, T n) ∩ S) :=
    Set.mem_insert_of_mem _ ⟨Set.mem_iUnion.mpr ⟨n, h⟩, a⟩
  rw [ef] at m
  obtain ⟨i, rfl⟩ := m
  exact inf_le_left.trans (SigmaSublocale.iInf_le f i)

end SigmaSublocale

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw ReportFamily Search
open SigmaSublocale (IsFitted openSub closedSub IsGDelta)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
    {fit : IsFitted X} {P : LowerSet (Hull μ fit)} {Z : SigmaSublocale X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "C" => carrier J
local notation "R" => Random.ran μ

theorem ClosedAnswers.enlarge (h : ClosedAnswers J P) (p : ⊥ ∈ P)
    (le : obstruction J P ⊤ ≤ Z) (g : IsGDelta Z) :
    ∃ (U : ℕ → X) (W : ℕ → H), Z ≤ SigmaSublocale.iInf (fun n => openSub (U n)) ∧
      SigmaSublocale.iInf (fun n => openSub (U n)) ⊓ R ≤ Z ∧
      ∀ i, IsCompl (J (U i)) (W i) ∧ W i ∈ P := by
  let S : Set (SigmaSublocale X) :=
    {Y | ∃ U F, IsCompl (J U) F ∧ F ∈ P ∧ Z ≤ openSub U ∧ Y = openSub U}
  have non : S.Nonempty := ⟨_, ⊤, ⊥, by rw [(J).map_top]; exact isCompl_top_bot,
    p, by rw [SigmaSublocale.openSub_top]; exact le_top, rfl⟩
  have eq : sInf S ⊓ R ≤ Z := by
    apply fit
    intro V above
    have sub : sInf S ⊓ R ≤ openSub V ⊔ obstruction J P ⊤ := by
      rw [obstruction, SigmaSublocale.sup_sInf]
      apply le_sInf
      rintro _ ⟨_, ⟨D, d, K, k, rfl⟩, rfl⟩
      obtain ⟨U, F, c, inside, good⟩ := h D d
      obtain ⟨G, pair⟩ := complemented μ fit (V ⊔ U)
      have small : G ≤ F := c.Antitone pair ((J).monotone le_sup_right)
      have m : openSub (V ⊔ U) ∈ S := ⟨_, G, pair, P.lower small good,
        above.trans (SigmaSublocale.openSub_mono le_sup_left), rfl⟩
      apply le_trans (inf_le_inf_right R (sInf_le m))
      rw [SigmaSublocale.openSub_sup, inf_sup_right, top_inf_eq]
      apply sup_le_sup inf_le_left
      have l : J U ≤ K := k.disjoint_left_iff.mp (c.disjoint.mono_right inside)
      have e := eventOf.open_carrier (μ := μ) (fit := fit) U
      exact e.ge.trans (carrier.mono l)
    exact sub.trans (sup_le le_rfl (le.trans above))
  obtain ⟨T, all, m⟩ := SigmaSublocale.IsGDelta.countable_meet non g eq
  have ex (n) : ∃ U F, IsCompl (J U) F ∧ F ∈ P ∧ Z ≤ openSub U ∧ T n = openSub U := all n
  choose U W c good up e using ex
  exact ⟨U, W, SigmaSublocale.le_iInf _ _ up, by rw [← funext e]; exact m,
    fun i => ⟨c i, good i⟩⟩

theorem first_removes (W : ℕ → Clopen H) (cov : σSup (fun i => (W i).elt) = ⊤) :
    Removes J Z (labelReports J (firstAnswer W cov)) ↔ ∀ i, (W i).elt ∈ avoids J Z := by
  let a := firstAnswer W cov
  constructor
  · intro h
    have cell (i : ℕ) : Disjoint (C (first W i)) Z := by
      rw [← firstAnswer_eq W cov]
      exact h.charts_le (faithful μ fit) (hull_boolean fit) fit (label_charts J a i)
    have past (i) : Disjoint (C (seen W i).elt) Z := by
      induction i with
      | zero =>
        change Disjoint (C ⊥) Z
        rw [carrier.bot]
        exact disjoint_bot_left
      | succ i ih =>
        have eq : (seen W (i+1)).elt = first W i ⊔ (seen W i).elt := by
          change (W i).elt ⊔ (seen W i).elt = _
          rw [first, sup_inf_right, sup_comm (seen W i).compl, (seen W i).isCompl'.sup_eq_top,
            inf_top_eq]
        rw [eq, carrier.sup]
        exact (cell i).sup_left ih
    exact fun i => (past (i+1)).mono_left (carrier.mono le_sup_left)
  intro good
  exact removes_of_solves (faithful μ fit) (hull_boolean fit) fit (label_decisions J a).1
    ⟨cells a, label_cover a, fun i => ⟨label_mem _ _ _,
      (avoids J Z).lower (by
        rw [cells, show a = firstAnswer W cov from rfl, firstAnswer_eq]
        exact inf_le_left) (good i)⟩⟩

theorem closed_cover_of_null {U : ℕ → X} {W : ℕ → H} (c : ∀ i, IsCompl (J (U i)) (W i))
    (le : SigmaSublocale.iInf (fun n => openSub (U n)) ⊓ R ≤ Z)
    (null : μ.outerSub Z = 0) :
    σSup W = ⊤ := by
  obtain ⟨D, d⟩ := (hull_boolean fit).exists_isCompl (σSup W)
  have sub : C D ≤ Z := by
    apply le_trans (le_inf ?_ (eventOf.carrier_le_ran D)) le
    apply SigmaSublocale.le_iInf
    intro n
    exact carrier.le_open_iff.mpr ((c n).le_left_iff.mpr
      (d.symm.disjoint.mono_right (le_σSup W n)))
  have empty : D = ⊥ := bot_unique ((eventOf.gc _ _ |>.mp sub).trans
    ((eventOf.null_iff (fit := fit)).mpr null).le)
  simpa only [empty, sup_bot_eq] using d.sup_eq_top

variable {S : Set (Hull μ fit)} {Y : SigmaSublocale X}

theorem Removes.null (h : Removes J Z S) : μ.outerSub Z = 0 := by
  rw [← eventOf.null_iff (fit := fit)]
  by_contra ne
  obtain ⟨F, _, hit, U, sub, off⟩ := h _ ne
  have le : eventOf μ fit Z ≤ J U :=
    (eventOf.mono sub).trans (eventOf.of_open _).le
  exact hit (bot_unique (le_inf le_rfl (inf_le_right.trans le) |>.trans off.le_bot))

theorem Removes.relative (h : Removes J Z S) (s : ReportFamily J S)
    (le : Y ⊓ R ≤ Z) : Removes J Y S := by
  intro E ne
  obtain ⟨F, f, hit, ok⟩ := h E ne
  have a : Disjoint (C (F ⊓ E)) Z := refute_le_avoids ok
  have good : F ⊓ E ∈ resolution J (refute J Y) := by
    rw [refute_resolution (faithful μ fit) (hull_boolean fit) fit]
    change Disjoint (C (F ⊓ E)) Y
    apply disjoint_iff.mpr
    apply bot_unique
    exact (le_inf inf_le_left ((le_inf inf_le_right
      (inf_le_left.trans (eventOf.carrier_le_ran _))).trans le)).trans a.le_bot
  obtain ⟨U, live, good⟩ := good.2 _ le_rfl hit
  exact ⟨_, s.inf (s.old U) f, by rw [inf_assoc]; exact ⟨live, good⟩⟩

/-- Relative to Ran this label removes precisely the given Gδ. -/
theorem first_exact {U : ℕ → X} {W : ℕ → Clopen H}
    (c : ∀ i, IsCompl (J (U i)) (W i).elt) (cov : σSup (fun i => (W i).elt) = ⊤) :
    Removes J Y (labelReports J (firstAnswer W cov)) ↔
      Y ⊓ R ≤ SigmaSublocale.iInf (fun n => openSub (U n)) := by
  rw [first_removes]
  have test (i) : (W i).elt ∈ avoids J Y ↔ Y ⊓ R ≤ openSub (U i) := by
    change Disjoint (C (W i).elt) Y ↔ _
    rw [eventOf.closed_carrier (c i), ← (closedSub_isCompl_openSub
      (U i)).disjoint_left_iff, disjoint_iff, disjoint_iff, inf_assoc,
      inf_comm R, inf_comm (closedSub _)]
  exact ⟨fun h => SigmaSublocale.le_iInf _ _ fun i => (test i).mp (h i),
    fun h i => (test i).mpr (h.trans (SigmaSublocale.iInf_le _ i))⟩

/-- Every null Gδ enlargement of the obstruction is achievable
relative to Ran by a sufficient integer. -/
theorem ClosedAnswers.exact_label (h : ClosedAnswers J P) (p : ⊥ ∈ P)
    (le : obstruction J P ⊤ ≤ Z) (g : IsGDelta Z) (null : μ.outerSub Z = 0) :
    ∃ S, ByLabel J (P : Set H) S ∧ ∀ Y, Removes J Y S ↔ Y ⊓ R ≤ Z := by
  obtain ⟨U, W, up, sub, ok⟩ := h.enlarge p le g
  let T : ℕ → Clopen H := fun i => ⟨W i, _, (ok i).1.symm⟩
  have cov : σSup (fun i => (T i).elt) = ⊤ :=
    closed_cover_of_null (fun i => (ok i).1) sub null
  refine ⟨_, ⟨firstAnswer T cov, rfl, fun i => ?_⟩, fun Y => ?_⟩
  · rw [firstAnswer_eq]
    exact P.lower inf_le_left (ok i).2
  rw [first_exact (U := U) (fun i => (ok i).1) cov]
  exact ⟨fun a => (le_inf a inf_le_right).trans sub, fun a => a.trans up⟩

/-- The fourth condition takes care of distinctions invisible to
the original measurement. It follows automatically from faithfulness. -/
theorem ClosedAnswers.exact_iff (h : ClosedAnswers J P) (p : ⊥ ∈ P) :
    (∃ S, Refinement μ fit S ∧ Solves (P : Set H) S ∧ RemovesExactly J Z S) ↔
    obstruction J P ⊤ ≤ Z ∧ IsGDelta Z ∧ μ.outerSub Z = 0 ∧
      ∀ Y, Y ⊓ R ≤ Z → Y ≤ Z := by
  constructor
  · rintro ⟨S, s, ok, exactZ⟩
    have rem := (exactZ Z).mpr le_rfl
    obtain ⟨G, g, le, r⟩ := rem.gdelta s
    have eq := le_antisymm le ((exactZ G).mp r)
    exact ⟨(exactZ _).mp (h.removes (s.family fit) ok), eq ▸ g, rem.null,
      fun Y sub => (exactZ _).mp (rem.relative (s.family fit) sub)⟩
  rintro ⟨le, g, null, sat⟩
  obtain ⟨S, lab, r⟩ := h.exact_label p le g null
  exact ⟨S, lab.decisions.refinement fit, lab.solves, fun Y => (r Y).trans
    ⟨sat Y, fun a => inf_le_left.trans a⟩⟩

theorem ClosedAnswers.exact_label_iff (h : ClosedAnswers J P) (p : ⊥ ∈ P) :
    (∃ S, ByLabel J (P : Set H) S ∧ RemovesExactly J Z S) ↔
    ∃ S, Refinement μ fit S ∧ Solves (P : Set H) S ∧ RemovesExactly J Z S := by
  constructor
  · rintro ⟨S, lab, r⟩
    exact ⟨S, lab.decisions.refinement fit, lab.solves, r⟩
  intro yes
  obtain ⟨le, g, null, sat⟩ := (h.exact_iff p).mp yes
  obtain ⟨S, lab, r⟩ := h.exact_label p le g null
  exact ⟨S, lab, fun Y => (r Y).trans ⟨sat Y, fun a => inf_le_left.trans a⟩⟩

theorem ClosedAnswers.exact_price_iff (h : ClosedAnswers J P) (p : ⊥ ∈ P) :
    (∃ x, UnitPrice fit x ∧ Solves (P : Set H) (priceReports fit (fun _ : Unit => x)) ∧
      RemovesExactly J Z (priceReports fit (fun _ : Unit => x))) ↔
    ∃ S, Refinement μ fit S ∧ Solves (P : Set H) S ∧ RemovesExactly J Z S := by
  constructor
  · rintro ⟨x, _, ok, r⟩
    exact ⟨_, priceReports_refinement fit _, ok, r⟩
  intro yes
  obtain ⟨S, lab, r⟩ := (h.exact_label_iff p).mpr yes
  have ok := lab.solves
  obtain ⟨a, e, _⟩ := lab
  obtain ⟨x, unit, _, eq⟩ := label_price fit a
  exact ⟨x, unit, (e.trans eq) ▸ ok, (e.trans eq) ▸ r⟩

theorem ClosedAnswers.exact_faithful_iff (h : ClosedAnswers J P) (p : ⊥ ∈ P)
    (faith : Random.IsFaithful μ) :
    (∃ S, Refinement μ fit S ∧ Solves (P : Set H) S ∧ RemovesExactly J Z S) ↔
    obstruction J P ⊤ ≤ Z ∧ IsGDelta Z ∧ μ.outerSub Z = 0 := by
  simp only [h.exact_iff p, ran_eq_top_of_faithful fit faith, inf_top_eq,
    imp_self, implies_true, and_true]

end
end LocaleLean.Integration.EventTask
