/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.RegionObservers

/-! # When does every feasible task have a least observer?

A condition on the overlap of each covering pair of events suffices.
It implies that every family of reports between the original tests
and the full event algebra reveals all subevents of a region, and
adds nothing else. Necessity already follows by testing whether two
single decisions solving the same binary menu have a common solution
weaker than both.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw ReportFamily
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "I" => oldInterior μ fit

/-- On the region where both answers are valid, certificates for
one or other answer already cover. The certificate may vary locally. -/
def CoversOverlap (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X) : Prop :=
  ∀ A C : Hull μ fit, A ⊔ C = ⊤ →
    A ⊓ C ≤ (oldInterior μ fit).box A ⊔ (oldInterior μ fit).box C

variable {A C D F E K : Hull μ fit} {S : Set (Hull μ fit)}

/-- If the forced reports suffice, the overlap has to be covered by
old certificates. This test applies to a single pair. -/
theorem overlap_of_traces (cov : A ⊔ C = ⊤) (ok : Binary (traces J (either A C)) A C) :
    A ⊓ C ≤ (I).box A ⊔ (I).box C := by
  obtain ⟨W, full, good⟩ := ok
  rw [← top_inf_eq (A ⊓ C), ← full, SigmaFrame.σSup_inf_eq]
  apply σSup_le
  intro i
  rcases (good i).2 with a | c
  · obtain ⟨U, e⟩ := (good i).1 C (.inr le_rfl)
    have le : J U ≤ A := by
      rw [← inf_top_eq (J U), ← cov, inf_sup_left, ← e]
      exact sup_le inf_le_right (inf_le_left.trans a)
    exact (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans
      (e.le.trans (inf_le_left.trans ((old_le (Set.mem_range_self U) le).trans le_sup_left)))
  obtain ⟨U, e⟩ := (good i).1 A (.inl le_rfl)
  have le : J U ≤ C := by
    rw [← inf_top_eq (J U), ← cov, inf_sup_left, ← e]
    exact sup_le (inf_le_left.trans c) inf_le_right
  exact (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
    (e.le.trans (inf_le_left.trans ((old_le (Set.mem_range_self U) le).trans le_sup_right)))

/-- Every part of F missed by its interior is old-closed.
Only closed density and the overlap law enter the argument. -/
theorem CoversOverlap.closed (h : CoversOverlap μ fit) (sub : E ≤ F)
    (miss : Disjoint E ((I).box F)) (c : IsCompl E C) : C ∈ Set.range J := by
  have cov : F ⊔ C = ⊤ := top_unique
    (c.sup_eq_top.ge.trans (sup_le_sup_right sub C))
  have base : (I).box F ≤ (I).box C :=
    old_le (old_report _) (c.disjoint_left_iff.mp miss.symm)
  have part : F ⊓ C ≤ (I).box C :=
    (h F C cov).trans (sup_le base le_rfl)
  obtain ⟨K, d⟩ := (hull_boolean fit).exists_isCompl F
  have rest : K ≤ (I).box C := by
    obtain ⟨U, L, pair, eq⟩ := (hull_covers fit).normal_form
      (faithful μ fit) (complemented μ fit) K
    rw [← eq]
    apply σSup_le
    intro i
    have small : L i ≤ K := (le_σSup L i).trans eq.le
    have right : L i ≤ C := c.disjoint_left_iff.mp (d.symm.disjoint.mono small sub)
    have openSub : (I).box (F ⊔ L i) ⊓ J (U i) ≤ (I).box F := by
      apply (I).greatest
      · rw [(I).inf, (I).idem, old_fixed.mpr (Set.mem_range_self _)]
      exact (pair i).inf_left_le_of_le_sup_right ((I).le _)
    have bound : (I).box (F ⊔ L i) ≤ (I).box C := by
      apply old_le (old_report _)
      apply c.disjoint_left_iff.mp
      have dis : E ≤ J (U i) := (pair i).disjoint_right_iff.mp
        (d.disjoint.mono sub small)
      apply disjoint_iff.mpr
      exact bot_unique ((le_inf (le_inf inf_le_left (inf_le_right.trans dis))
        inf_le_right).trans ((inf_le_inf_right E openSub).trans miss.symm.le_bot))
    have cov' : (F ⊔ L i) ⊔ C = ⊤ :=
      top_unique (cov.ge.trans (sup_le_sup_right le_sup_left _))
    exact (le_inf le_sup_right right).trans ((h _ _ cov').trans (sup_le bound le_rfl))
  rw [← old_fixed]
  apply le_antisymm ((I).le _)
  refine (top_inf_eq C).ge.trans ?_
  rw [← d.sup_eq_top, inf_sup_right]
  exact sup_le part (inf_le_left.trans rest)

/-- The extra part of any report F is itself a report. It can be
extracted by an intersection with an old open. -/
theorem CoversOverlap.extra (h : CoversOverlap μ fit) (fam : ReportFamily J S)
    (f : F ∈ S) (c : IsCompl ((I).box F) C) : F ⊓ C ∈ S := by
  have cov : F ⊔ C = ⊤ := top_unique
    (c.sup_eq_top.ge.trans (sup_le_sup_right ((I).le F) C))
  have le : F ⊓ C ≤ (I).box C :=
    Disjoint.left_le_of_le_sup_left (h F C cov) (c.symm.disjoint.mono_left inf_le_right)
  rw [show F ⊓ C = F ⊓ (I).box C from
    le_antisymm (le_inf inf_le_left le) (inf_le_inf_left F ((I).le C))]
  exact fam.inf f (old_mem fam _)

/-- All subevents of the extra part are reports. -/
theorem CoversOverlap.subevents (h : CoversOverlap μ fit) (fam : ReportFamily J S)
    (f : F ∈ S) (c : IsCompl ((I).box F) C) (le : E ≤ F ⊓ C) : E ∈ S := by
  obtain ⟨K, d⟩ := (hull_boolean fit).exists_isCompl E
  obtain ⟨A, p⟩ := (hull_boolean fit).exists_isCompl (F ⊓ C ⊓ K)
  obtain ⟨U, u⟩ := h.closed (inf_le_left.trans inf_le_left)
    (c.symm.disjoint.mono_left (inf_le_left.trans inf_le_right)) p
  have eq : F ⊓ C ⊓ A = E := by
    refine le_antisymm (d.disjoint_right_iff.mp ?_)
      (le_inf le (p.disjoint_left_iff.mp (d.disjoint.mono_right inf_le_right)))
    rw [disjoint_iff, inf_right_comm, p.inf_eq_bot]
  rw [← eq, ← u]
  exact fam.inf (h.extra fam f c) (fam.old _)

/-- In this case relative separation is automatic at every intermediate
σ-frame, including raw intersections. -/
theorem CoversOverlap.fitted (h : CoversOverlap μ fit) (fam : ReportFamily J S) :
    Refinement μ fit S := by
  have sep (F) (f : F ∈ S) : SeparatesAt S F := by
    obtain ⟨C, c⟩ := (hull_boolean fit).exists_isCompl ((I).box F)
    have sub : Set.range J ⊆ S := by rintro _ ⟨V, rfl⟩; exact fam.old V
    have old := ((original fit μ).separatesAt fit (old_report F)).mono sub
    obtain ⟨K, d⟩ := (hull_boolean fit).exists_isCompl (F ⊓ C)
    have o := h.closed inf_le_left (c.symm.disjoint.mono_left inf_le_right) d
    have new := SeparatesAt.of_complement (h.extra fam f c) (sub o) d
    have e : (I).box F ⊔ F ⊓ C = F := by
      rw [sup_inf_left, c.sup_eq_top, inf_top_eq, sup_eq_right.mpr ((I).le F)]
    refine e ▸ ?_
    rw [sup_eq_σSup]
    apply SeparatesAt.join
    rintro (_ | i)
    · exact old
    exact new
  exact Refinement.of_separates fit fam fun _ Z f _ bad => sep _ f Z bad

theorem CoversOverlap.reveal_eq (h : CoversOverlap μ fit) (T : Observer μ fit) :
    reveal (discretePart T) = T := by
  refine le_antisymm ((reveal_discrete_gc _ _).mpr le_rfl) ?_
  intro F f
  obtain ⟨C, c⟩ := (hull_boolean fit).exists_isCompl ((I).box F)
  apply reveal_iff.mpr
  rw [sup_comm, c.symm.le_sup_right_iff_inf_left_le, ← reveal_discrete_gc, reveal_le_iff]
  exact fun _ le => h.subevents (T.property.family fit) f c le

/-- Classification of the entire observer order by a Boolean interval. -/
def CoversOverlap.equiv (h : CoversOverlap μ fit) :
    Observer μ fit ≃o Set.Ici (discretePart (⊥ : Observer μ fit)) where
  toFun T := ⟨discretePart T, reveal_discrete_gc.monotone_u bot_le⟩
  invFun R := reveal R.val
  left_inv T := h.reveal_eq T
  right_inv R := Subtype.ext ((discrete_reveal R.val).trans
    (sup_eq_right.mpr R.property))
  map_rel_iff' := by
    intro A B
    change discretePart A ≤ discretePart B ↔ A ≤ B
    rw [← reveal_discrete_gc, h.reveal_eq]

/-- The minimum extra region also gives the least unrestricted solution. -/
theorem CoversOverlap.least (h : CoversOverlap μ fit) {P : LowerSet H}
    (ok : Solves (P : Set H) Set.univ) :
    IsLeast {S | Refinement μ fit S ∧ Solves P S} (reveal (uncovered P ⊤)).val := by
  refine ⟨⟨(reveal _).property, (least_region ok).1⟩, ?_⟩
  rintro S ⟨s, sol⟩
  let T : Observer μ fit := ⟨S, s⟩
  have upper : Solves P (reveal (discretePart T)).val := by rw [h.reveal_eq]; exact sol
  exact (reveal_discrete_gc _ T).mpr ((least_region ok).2 upper)

/-- A localized form includes the potential domain D even if D is not
observable. It gives a principal condition whenever D is feasible. -/
theorem CoversOverlap.logic_iff (h : CoversOverlap μ fit) (T : Observer μ fit)
    (P : LowerSet H) (D : H) :
    D ∈ logic T P ↔ D ∈ logic (⊤ : Observer μ fit) P ∧ reveal (uncovered P D) ≤ T := by
  have e := reveal_logic P D (discretePart T)
  rw [h.reveal_eq] at e
  rwa [reveal_discrete_gc]

/-- Preservation of all meets inside the interval topped by full logic.
The empty meet in the entire nucleus lattice is the inconsistent rule. -/
theorem CoversOverlap.logic_sInf (h : CoversOverlap μ fit) (C : Set (Observer μ fit)) :
    logic (sInf C) = logic (⊤ : Observer μ fit) ⊓ sInf (logic '' C) := by
  refine le_antisymm (le_inf (logic_le_iff.mpr le_top) (le_sInf ?_)) ?_
  · rintro _ ⟨T, t, rfl⟩
    exact logic_le_iff.mpr (sInf_le t)
  intro P D d
  apply (h.logic_iff _ _ _).mpr
  refine ⟨d.1, le_sInf fun T t => ?_⟩
  have le : sInf (logic '' C) ≤ logic T := sInf_le (Set.mem_image_of_mem _ t)
  exact ((h.logic_iff T P D).mp (le P d.2)).2

theorem CoversOverlap.logic_inf (h : CoversOverlap μ fit) (T V : Observer μ fit) :
    logic (T ⊓ V) = logic T ⊓ logic V := by
  refine le_antisymm (le_inf (logic_le_iff.mpr inf_le_left)
    (logic_le_iff.mpr inf_le_right)) ?_
  intro P D d
  have a := (h.logic_iff T P D).mp d.1
  have b := (h.logic_iff V P D).mp d.2
  exact (h.logic_iff _ _ _).mpr ⟨a.1, le_inf a.2 b.2⟩

theorem union_decisions {B : Type u} [SigmaFrame B] {A C : B} (cov : A ⊔ C = ⊤) :
    decideEvent A ⊔ decideEvent C = binaryMenu A C := by
  ext W
  change ((W ≤ A ∨ Disjoint W A) ∨ W ≤ C ∨ Disjoint W C) ↔ W ≤ A ∨ W ≤ C
  constructor
  · rintro ((a | d) | c | d)
    · exact .inl a
    · exact .inr (Disjoint.left_le_of_le_sup_left (le_top.trans cov.ge) d)
    · exact .inr c
    exact .inl (Disjoint.left_le_of_le_sup_right (le_top.trans cov.ge) d)
  exact fun w => w.imp Or.inl Or.inl

/-- Every feasible binary request is the meet of the logics of the
two observers each deciding one of its answers. -/
theorem binary_request (cov : A ⊔ C = ⊤) :
    request fit (binaryMenu A C) = request fit (decideEvent A) ⊓
      request fit (decideEvent C) := by
  simp only [request, ← sup_inf_left, ← union_decisions cov]
  congr 1
  ext P : 1
  exact sup_himp_distrib _ _ _

theorem binary_weakest {T V : Observer μ fit}
    (t : logic T = request fit (decideEvent A))
    (v : logic V = request fit (decideEvent C)) (cov : A ⊔ C = ⊤) :
    IsLeast {S | Refinement μ fit S ∧ Binary S A C} (T ⊓ V).val ↔
      logic (T ⊓ V) = logic T ⊓ logic V := by
  change IsLeast {S | Refinement μ fit S ∧ Solves (binaryMenu A C) S} _ ↔ _
  rw [least_iff_open, binary_request cov, t, v]

theorem decisions_solve {T V : Observer μ fit}
    (t : logic T = request fit (decideEvent A))
    (v : logic V = request fit (decideEvent C)) (cov : A ⊔ C = ⊤) :
    Binary T.val A C ∧ Binary V.val A C := by
  rw [← show Solves (binaryMenu A C) T.val ↔ Binary T.val A C from Iff.rfl,
    ← show Solves (binaryMenu A C) V.val ↔ Binary V.val A C from Iff.rfl,
    ← request_le_iff, ← request_le_iff, binary_request cov, t, v]
  exact ⟨inf_le_left, inf_le_right⟩

/-- For a single binary menu, even the existence of a common solving
coarsening of its two decision observers implies leastness. -/
theorem common_binary_iff {T V : Observer μ fit}
    (t : logic T = request fit (decideEvent A))
    (v : logic V = request fit (decideEvent C)) (cov : A ⊔ C = ⊤) :
    (∃ W : Observer μ fit, W ≤ T ∧ W ≤ V ∧ Binary W.val A C) ↔
      ∃ S, IsLeast {U | Refinement μ fit U ∧ Binary U A C} S := by
  constructor
  · rintro ⟨W, l, r, ok⟩
    have le := (request_le_iff W (binaryMenu A C)).mpr ok
    rw [binary_request cov, ← t, ← v] at le
    exact ⟨_, (binary_weakest t v cov).mpr (le_antisymm (le_inf
      (logic_le_iff.mpr inf_le_left) (logic_le_iff.mpr inf_le_right))
      (le.trans (logic_le_iff.mpr (le_inf l r))))⟩
  rintro ⟨S, ⟨s, ok⟩, least⟩
  have both := decisions_solve t v cov
  exact ⟨⟨S, s⟩, least ⟨T.property, both.1⟩, least ⟨V.property, both.2⟩, ok⟩

theorem binary_least_overlap (cov : A ⊔ C = ⊤)
    (ok : ∃ S, IsLeast {U | Refinement μ fit U ∧ Binary U A C} S) :
    A ⊓ C ≤ (I).box A ⊔ (I).box C := by
  obtain ⟨S, least⟩ := ok
  obtain ⟨rfl, _, h⟩ := (least_trace_iff fit (either_lower A C)).mp least
  exact overlap_of_traces cov h

/-- Universal weakest refinement for all tasks is already decided by
an inequality on pairs of events in the original interior algebra. -/
theorem all_least_iff :
    (∀ P : LowerSet H, Solves (P : Set H) Set.univ →
      ∃ S, IsLeast {T | Refinement μ fit T ∧ Solves P T} S) ↔ CoversOverlap μ fit := by
  refine ⟨fun h A C cov => binary_least_overlap cov ?_, fun h P ok => ⟨_, h.least ok⟩⟩
  exact h (binaryMenu A C) (binary_of_pair cov (Set.mem_univ A) (Set.mem_univ C))

theorem binary_least_iff :
    (∀ A C : H, A ⊔ C = ⊤ →
      ∃ S, IsLeast {T | Refinement μ fit T ∧ Binary T A C} S) ↔ CoversOverlap μ fit := by
  refine ⟨fun h A C cov => binary_least_overlap cov (h A C cov), fun h A C cov => ?_⟩
  exact all_least_iff.mpr h (binaryMenu A C)
    (binary_of_pair cov (Set.mem_univ A) (Set.mem_univ C))

theorem inf_iff_overlap :
    (∀ T V : Observer μ fit, logic (T ⊓ V) = logic T ⊓ logic V) ↔ CoversOverlap μ fit := by
  refine ⟨fun h A C cov => ?_, CoversOverlap.logic_inf⟩
  obtain ⟨T, t⟩ := decision_observer A
  obtain ⟨V, v⟩ := decision_observer C
  exact binary_least_overlap cov ⟨_, (binary_weakest t v cov).mpr (h _ _)⟩

theorem meets_iff_overlap :
    (∀ C : Set (Observer μ fit),
      logic (sInf C) = logic (⊤ : Observer μ fit) ⊓ sInf (logic '' C)) ↔
    CoversOverlap μ fit := by
  refine ⟨fun h => inf_iff_overlap.mp ?_, CoversOverlap.logic_sInf⟩
  intro T V
  have e := h {T, V}
  rw [sInf_insert, sInf_singleton, Set.image_insert_eq, Set.image_singleton, sInf_insert,
    sInf_singleton, inf_eq_right.mpr (inf_le_left.trans (logic_le_iff.mpr le_top))] at e
  exact e

theorem regions_iff_overlap :
    (∀ T : Observer μ fit, ∃ R, reveal R = T) ↔ CoversOverlap μ fit := by
  refine ⟨fun h => all_least_iff.mp fun P ok => ?_, fun h T => ⟨_, h.reveal_eq T⟩⟩
  refine ⟨_, ⟨(reveal _).property, (least_region ok).1⟩, ?_⟩
  rintro S ⟨s, sol⟩
  let T : Observer μ fit := ⟨S, s⟩
  obtain ⟨R, eq⟩ := h T
  have solve : Solves P (reveal R).val := by rw [eq]; exact sol
  have le := reveal_discrete_gc.monotone_l ((least_region ok).2 solve)
  rw [eq] at le
  exact le

/-- A failure is witnessed by a pair of competing one-bit solutions. -/
theorem incompatible_bits (h : ¬ CoversOverlap μ fit) :
    ∃ A C : H, ∃ T V : Observer μ fit, A ⊔ C = ⊤ ∧
      logic T = request fit (decideEvent A) ∧ logic V = request fit (decideEvent C) ∧
      Binary T.val A C ∧ Binary V.val A C ∧
      ¬ ∃ W : Observer μ fit, W ≤ T ∧ W ≤ V ∧ Binary W.val A C := by
  rw [← binary_least_iff] at h
  push Not at h
  obtain ⟨A, C, cov, no⟩ := h
  obtain ⟨T, t⟩ := decision_observer A
  obtain ⟨V, v⟩ := decision_observer C
  have both := decisions_solve t v cov
  refine ⟨A, C, T, V, cov, t, v, both.1, both.2, fun common => ?_⟩
  obtain ⟨S, least⟩ := (common_binary_iff t v cov).mp common
  exact no S least


end
end LocaleLean.Integration.EventTask
