/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PriorityTasks
import LocaleLean.Integration.BinaryPromotion
import LocaleLean.Integration.Maximal

/-! # Separate decisions of old opens versus full observation

The two task nuclei agree exactly when each nonzero event contains
a relatively old-open piece on which every subevent is relatively
old-open. Countable generation is not assumed.
-/

namespace LocaleLean.Integration.EventTask
open SigmaValuation SigmaCompleteLattice Conditioning TailLaw
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X B : Type u} [SigmaFrame X] [SigmaFrame B] (b : X →σ B)
  {ν : SigmaValuation B} (faith : Random.IsFaithful ν) (bool : ComplementedLattice B)
local notation "fullLogic" => taskNucleus (SigmaFrameHom.id : B →σ B)

/-- Every nonempty E contains a nonempty relatively old-open piece
all of whose subevents are also relatively old-open in E. -/
def FullPieces : Prop :=
  ∀ E : B, E ≠ ⊥ → ∃ D, D ≤ E ∧ D ≠ ⊥ ∧ ∀ A ≤ D, ∃ V, b V ⊓ E = A

include faith bool in
theorem full_iff_pieces {D : B} {P : LowerSet B} (bot : ⊥ ∈ P) :
    D ∈ fullLogic P ↔ ∀ E ≤ D, E ≠ ⊥ → ∃ A, A ≤ E ∧ A ≠ ⊥ ∧ A ∈ P := by
  constructor
  · intro h E sub ne
    obtain ⟨W, hit, good⟩ := (task_le_resolution SigmaFrameHom.id P h).2 E sub ne
    exact ⟨_, inf_le_right, hit, good⟩
  intro h
  obtain ⟨U, good, max⟩ := countable_join faith P
  refine ⟨U, ?_, fun i => ?_⟩
  · change D ≤ σSup U
    obtain ⟨K, c⟩ := bool.exists_isCompl (σSup U)
    by_contra bad
    have nz : D ⊓ K ≠ ⊥ := fun e => bad (c.symm.disjoint_left_iff.mp (disjoint_iff.mpr e))
    obtain ⟨A, le, ne, a⟩ := h _ inf_le_left nz
    exact ne (bot_unique ((le_inf (max A a) (le.trans inf_le_right)).trans c.inf_eq_bot.le))
  apply P.lower inf_le_left
  change U i ∈ P
  exact (good i).elim id (fun e => e.symm ▸ bot)

include faith bool in
theorem resolution_le_full : resolution b ≤ fullLogic := by
  intro P D h
  refine (full_iff_pieces faith bool h.1).mpr fun E sub ne => ?_
  obtain ⟨V, hit, good⟩ := h.2 E sub ne
  exact ⟨_, inf_le_right, hit, good⟩

theorem FullPieces.full_le (h : FullPieces b) : fullLogic ≤ resolution b := by
  intro P D good
  have all := task_le_resolution (SigmaFrameHom.id : B →σ B) P good
  refine ⟨all.1, fun E sub ne => ?_⟩
  obtain ⟨F, le, hit, old⟩ := h E ne
  obtain ⟨W, nz, p⟩ := all.2 _ (le.trans sub) hit
  obtain ⟨V, eq⟩ := old _ (show W ⊓ F ≤ F from inf_le_right)
  exact ⟨V, by rw [eq]; exact ⟨nz, p⟩⟩

/-- No nonempty relatively old-open part of E is contained in A. -/
def thin (E : B) : LowerSet B :=
  ⟨{A | ∀ U, b U ⊓ E ≤ A → b U ⊓ E = ⊥},
    fun _ _ le h U sub => h U (sub.trans le)⟩

theorem not_resolved_thin {E : B} (ne : E ≠ ⊥) : E ∉ resolution b (thin b E) := by
  intro h
  obtain ⟨U, hit, small⟩ := h.2 E le_rfl ne
  exact hit (small U le_rfl)

include faith bool in
theorem fullPieces_of_le (h : fullLogic ≤ resolution b) : FullPieces b := by
  intro E ne
  have miss : E ∉ fullLogic (thin b E) := fun he => not_resolved_thin b ne (h _ he)
  have zero : ⊥ ∈ thin b E := fun _ le => bot_unique le
  rw [full_iff_pieces faith bool zero] at miss
  push Not at miss
  obtain ⟨D, sub, nz, dense⟩ := miss
  refine ⟨D, sub, nz, fun A le => ?_⟩
  let T := {W | ∃ U, W = b U ⊓ E ∧ W ≤ A}
  have bottom : ⊥ ∈ T := ⟨⊥, by rw [b.map_bot, bot_inf_eq], bot_le⟩
  have close (f : ℕ → B) (ok : ∀ i, f i ∈ T) : σSup f ∈ T := by
    choose V eq lo using ok
    exact ⟨σSup V, by rw [b.map_σSup, SigmaFrame.σSup_inf_eq, funext eq], σSup_le _ _ lo⟩
  obtain ⟨W, ⟨U, eq, lo⟩, max⟩ := greatest_of_σSup faith (· ∈ T) ⟨_, bottom⟩ close
  refine ⟨U, eq.symm.trans (le_antisymm lo ?_)⟩
  obtain ⟨K, c⟩ := bool.exists_isCompl W
  apply c.symm.disjoint_left_iff.mp
  apply disjoint_iff.mpr
  by_contra hit
  apply dense _ (inf_le_left.trans le) hit
  intro V piece
  have inside := max _ (show b V ⊓ E ∈ T from ⟨V, rfl, piece.trans inf_le_left⟩)
  exact bot_unique ((le_inf inside (piece.trans inf_le_right)).trans c.inf_eq_bot.le)

include faith bool in
theorem resolution_eq_full : resolution b = fullLogic ↔ FullPieces b :=
  ⟨fun h => fullPieces_of_le b faith bool h.ge,
    fun h => le_antisymm (resolution_le_full b faith bool) (h.full_le b)⟩

include faith bool in
/-- A countable order-dense family on a positive part of a faithful
finite Boolean measure algebra forces an atom there. -/
theorem atom_of_countable [IsFiniteValuation ν] {D : B} (nz : D ≠ ⊥)
    (W : ℕ → B) (hit : ∀ A ≤ D, A ≠ ⊥ → ∃ n, W n ≤ A ∧ W n ≠ ⊥) :
    ∃ A ≤ D, IsAtom A := by
  by_contra! no
  have pos : 0 < (ν D).toReal := ENNReal.toReal_pos
    (fun e => nz (faith ⊥ D bot_le (ν.map_bot.trans e.symm)).symm) (ν.measure_ne_top _)
  have choose (n : ℕ) (r : ℝ) (hr : 0 < r) :
      ∃ V, (ν V).toReal < r ∧ (W n ≤ D → W n ≠ ⊥ → V ≤ W n ∧ V ≠ ⊥) := by
    by_cases h : W n ≤ D ∧ W n ≠ ⊥
    · obtain ⟨V, le, ne, atom | small⟩ :=
        Certification.small_or_atom ν bool h.2 (half_pos hr)
      · exact (no V (le.trans h.1) atom).elim
      exact ⟨V, small.trans_lt (half_lt_self hr), fun _ _ => ⟨le, ne⟩⟩
    exact ⟨⊥, by simpa using hr, fun a c => (h ⟨a, c⟩).elim⟩
  obtain ⟨U, small, parts⟩ := ObservationFiltration.small_union (μ := ν) pos
    (fun n V => W n ≤ D → W n ≠ ⊥ → V ≤ W n ∧ V ≠ ⊥) choose
  obtain ⟨K, c⟩ := bool.exists_isCompl U
  have nonempty : D ⊓ K ≠ ⊥ := fun e =>
    small.not_ge (ENNReal.toReal_mono (ν.measure_ne_top _)
      (ν.mono (c.symm.disjoint_left_iff.mp (disjoint_iff.mpr e))))
  obtain ⟨i, sub, ne⟩ := hit _ inf_le_left nonempty
  obtain ⟨V, le, ok⟩ := parts i
  obtain ⟨inside, v⟩ := ok (sub.trans inf_le_left) ne
  exact v (bot_unique ((le_inf le (inside.trans (sub.trans inf_le_right))).trans c.inf_eq_bot.le))

theorem basis_hit_sub {U : ℕ → X}
    (detect : ∀ V T, ¬ V ≤ T → ∃ i, U i ≤ V ∧ ¬ U i ≤ T)
    {E : B} {V : X} (hit : b V ⊓ E ≠ ⊥) :
    ∃ i, U i ≤ V ∧ b (U i) ⊓ E ≠ ⊥ := by
  classical
  let f (n) := if U n ≤ V then U n else ⊥
  have le : V ≤ σSup f := by
    by_contra bad
    obtain ⟨n, sub, miss⟩ := detect _ _ bad
    exact miss (by simpa only [f, ite_eq_left sub] using le_σSup f n)
  by_contra! none
  apply hit
  apply bot_unique
  refine (inf_le_inf_right E (b.monotone le)).trans ?_
  rw [b.map_σSup, SigmaFrame.σSup_inf_eq]
  apply σSup_le
  intro i
  dsimp only [f]
  split
  · exact (none i ‹_›).le
  rw [b.map_bot, bot_inf_eq]

theorem basis_hit {U : ℕ → X}
    (detect : ∀ V T, ¬ V ≤ T → ∃ i, U i ≤ V ∧ ¬ U i ≤ T)
    {E : B} {V : X} (hit : b V ⊓ E ≠ ⊥) :
    ∃ i, b (U i) ⊓ E ≤ b V ⊓ E ∧ b (U i) ⊓ E ≠ ⊥ := by
  obtain ⟨i, le, nz⟩ := basis_hit_sub b detect hit
  exact ⟨i, inf_le_inf_right E (b.monotone le), nz⟩

include faith bool in
/-- On a countably based probability algebra the criterion becomes
the existence of a relatively open atom inside every nonzero event. -/
theorem fullPieces_iff_atoms [IsFiniteValuation ν] (basis : Certification.HasBasis X) :
    FullPieces b ↔ ∀ E : B, E ≠ ⊥ → ∃ V, IsAtom (b V ⊓ E) := by
  constructor
  · intro h E ne
    obtain ⟨D, _, pos, all⟩ := h E ne
    obtain ⟨U, detect⟩ := basis
    have hit : ∀ A ≤ D, A ≠ ⊥ → ∃ n, b (U n) ⊓ E ≤ A ∧ b (U n) ⊓ E ≠ ⊥ := by
      intro A le nz
      obtain ⟨V, rfl⟩ := all A le
      exact basis_hit b detect nz
    obtain ⟨A, sub, atom⟩ := atom_of_countable faith bool pos (fun i => b (U i) ⊓ E) hit
    obtain ⟨V, rfl⟩ := all A sub
    exact ⟨V, atom⟩
  intro h E pos
  obtain ⟨V, atom⟩ := h E pos
  refine ⟨_, inf_le_right, atom.1, fun A le => ?_⟩
  rcases atom.le_iff.mp le with rfl | rfl
  · exact ⟨⊥, by rw [b.map_bot, bot_inf_eq]⟩
  exact ⟨V, rfl⟩

theorem contains_decision {S : Set B} (s : ReportFamily b S) {A K : B}
    (c : IsCompl A K) (ok : Solves (decideEvent A) S) : A ∈ S ∧ K ∈ S := by
  apply And.intro <;> apply forced s ok
  · rintro D (le | dis)
    · exact ⟨⊤, by rw [b.map_top, top_inf_eq, inf_eq_right.mpr le]⟩
    exact ⟨⊥, by rw [b.map_bot, bot_inf_eq, disjoint_iff.mp dis.symm]⟩
  rintro D (le | dis)
  · exact ⟨⊥, by rw [b.map_bot, bot_inf_eq, disjoint_iff.mp (c.symm.disjoint.mono_right le)]⟩
  exact ⟨⊤, by rw [b.map_top, top_inf_eq, inf_eq_right.mpr (c.disjoint_left_iff.mp dis)]⟩

variable {μ : SigmaValuation X} [IsFiniteValuation μ] {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

theorem logic_full {S : Observer μ fit} (h : S.val = Set.univ) :
    logic S = taskNucleus (SigmaFrameHom.id : H →σ H) :=
  logic_eq S _ (by rw [h]; exact Set.eq_univ_iff_forall.mpr fun F => ⟨F, rfl⟩)

/-- In the lattice of actual observers, deciding the old opens separately
forces full observation by the closed normal form for hull events. -/
theorem resolution_observer {S : Observer μ fit} (h : resolution J ≤ logic S) :
    S.val = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro F
  obtain ⟨U, V, c, rfl⟩ := (hull_covers fit).normal_form (faithful μ fit) (complemented μ fit) F
  have s := S.property.family fit
  apply s.join
  intro i
  apply (contains_decision J s (c i) _).2
  rw [← logic_top]
  exact top_unique (((resolution_decide J _).mpr (SimpleExtension.Resolvable.old J (U i))).ge.trans
    (h _))

theorem resolution_representable_iff :
    (∃ S : Observer μ fit, resolution J = logic S) ↔ FullPieces J := by
  rw [← resolution_eq_full J (faithful μ fit) (hull_boolean fit)]
  exact ⟨fun ⟨S, h⟩ => h.trans (logic_full (S := S) (resolution_observer h.le)),
    fun h => ⟨⟨_, full fit⟩, h.trans (logic_full (S := ⟨_, full fit⟩) rfl).symm⟩⟩

end
end LocaleLean.Integration.EventTask
