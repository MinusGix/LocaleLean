/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.InteriorRepresentation
import LocaleLean.Integration.IndicatorReports

/-! # Families of reports over a fixed measured observer

The old reports already give closed density. Consequently the extra
condition for a family of tests to represent a fitted measured refinement
is relative separation. We can also forget distinctions on a closed
region without leaving this class.
-/

namespace LocaleLean.Integration
open SigmaCompleteLattice SigmaValuation Conditioning
open SigmaSublocale (IsFitted)
noncomputable section
universe u v

/-- A σ-subframe of the common event algebra containing the old tests. -/
structure ReportFamily {X : Type u} {B : Type v} [SigmaFrame X] [SigmaFrame B]
    (b : X →σ B) (S : Set B) : Prop where
  old (V : X) : b V ∈ S
  inf {F G : B} : F ∈ S → G ∈ S → F ⊓ G ∈ S
  join (f : ℕ → B) : (∀ i, f i ∈ S) → σSup f ∈ S

namespace ReportFamily
variable {X : Type u} {B : Type v} [SigmaFrame X] [SigmaFrame B]
  {b : X →σ B} {S : Set B}

theorem sup (h : ReportFamily b S) {F G} (f : F ∈ S) (g : G ∈ S) : F ⊔ G ∈ S := by
  rw [sup_eq_σSup]
  apply h.join
  rintro (_ | i)
  · exact f
  exact g

/-- A test for the complement of an old open. -/
def Decides (b : X →σ B) (S : Set B) (E : X) : Prop :=
  ∃ C ∈ S, IsCompl (b E) C

theorem decides_inf (h : ReportFamily b S) {E F : X} (e : Decides b S E)
    (f : Decides b S F) : Decides b S (E ⊓ F) := by
  obtain ⟨U, u, c⟩ := e
  obtain ⟨V, v, d⟩ := f
  exact ⟨_, h.sup u v, by rw [map_inf]; exact c.inf_sup d⟩

/-- Relative separation of one test, with any ambient event as the
comparison. The witnesses must still be observable. -/
def SeparatesAt (S : Set B) (A : B) : Prop :=
  ∀ Z, ¬ A ≤ Z → ∃ C D, C ∈ S ∧ D ∈ S ∧ A ⊔ C = ⊤ ∧ ¬ D ≤ Z ∧ D ⊓ C ≤ Z

end ReportFamily

namespace TailLaw
open ReportFamily
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  (fit : IsFitted X)

local notation "H" => Hull μ fit
local notation "J" => embed μ fit

/-- A representable refinement on the very same measured event algebra. -/
def Refinement (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X)
    (S : Set (Hull μ fit)) : Prop :=
  Set.range (embed μ fit) ⊆ S ∧ ∃ I : ObservationInterior (Hull μ fit),
    I.Arises (mass μ fit) ∧ ∀ F, I.box F = F ↔ F ∈ S

variable {S : Set (Hull μ fit)}

include fit in
theorem Refinement.family (ref : Refinement μ fit S) : ReportFamily J S := by
  obtain ⟨old, I, _, fixed⟩ := ref
  refine ⟨fun V => old ⟨V, rfl⟩, fun {F G} f g => ?_, fun a h => ?_⟩
  · rw [← fixed, I.inf, (fixed _).mpr f, (fixed _).mpr g]
  exact (fixed _).mp (I.fixed_join a fun i => (fixed _).mpr (h i))

include fit in
theorem Refinement.separates (ref : Refinement μ fit S) {A B : H}
    (a : A ∈ S) (b : B ∈ S) (bad : ¬ A ≤ B) :
    ∃ C D, C ∈ S ∧ D ∈ S ∧ A ⊔ C = ⊤ ∧ ¬ D ≤ B ∧ D ⊓ C ≤ B := by
  obtain ⟨_, I, h, fixed⟩ := ref
  have sep := ((I.arises_iff (faithful μ fit) (hull_boolean fit)).mp h).2
  obtain ⟨C, D, c, d, ok⟩ := sep _ _ ((fixed _).mpr a) ((fixed _).mpr b) bad
  exact ⟨C, D, (fixed _).mp c, (fixed _).mp d, ok⟩

include fit in
/-- Construct the interior of a report family. -/
theorem family_interior (s : ReportFamily J S) :
    ∃ I : ObservationInterior H, ∀ F, I.box F = F ↔ F ∈ S := by
  have best (F : H) : ∃ W, (W ∈ S ∧ W ≤ F) ∧ ∀ V, V ∈ S ∧ V ≤ F → V ≤ W := by
    apply greatest_of_σSup (faithful μ fit)
    · exact ⟨_, s.old ⊥, by rw [SigmaFrameHom.map_bot]; exact bot_le⟩
    exact fun f hf => ⟨s.join f (fun i => (hf i).1), σSup_le _ _ fun i => (hf i).2⟩
  choose b hb max using best
  have fixed (F) : b F = F ↔ F ∈ S :=
    ⟨fun e => e ▸ (hb F).1, fun h => le_antisymm (hb F).2 (max F F ⟨h, le_rfl⟩)⟩
  have mono : Monotone b := fun _ _ le => max _ _ ⟨(hb _).1, (hb _).2.trans le⟩
  refine ⟨⟨b, fun F => (hb F).2, fun F => (fixed _).mpr (hb F).1,
    (fixed _).mpr (by simpa using s.old ⊤), ?_⟩, fixed⟩
  exact fun F G => le_antisymm (le_inf (mono inf_le_left) (mono inf_le_right))
    (max _ _ ⟨s.inf (hb F).1 (hb G).1, inf_le_inf (hb F).2 (hb G).2⟩)

include fit in
theorem Refinement.of_separates (s : ReportFamily J S)
    (sep : ∀ A B, A ∈ S → B ∈ S → ¬ A ≤ B →
      ∃ C D, C ∈ S ∧ D ∈ S ∧ A ⊔ C = ⊤ ∧ ¬ D ≤ B ∧ D ⊓ C ≤ B) :
    Refinement μ fit S := by
  obtain ⟨I, fixed⟩ := family_interior fit s
  refine ⟨?_, I, (I.arises_iff (faithful μ fit) (hull_boolean fit)).mpr ⟨?_, ?_⟩, fixed⟩
  · rintro _ ⟨V, rfl⟩
    exact s.old V
  · intro F ne
    obtain ⟨U, V, c, rfl⟩ := (hull_covers fit).normal_form
      (faithful μ fit) (complemented μ fit) F
    obtain ⟨i, nz⟩ : ∃ i, V i ≠ ⊥ := by
      by_contra! zero
      exact ne (bot_unique (σSup_le _ _ fun i => (zero i).le))
    exact ⟨_, _, (fixed _).mpr (s.old (U i)), c i, nz, le_σSup V i⟩
  intro F B hf hb bad
  obtain ⟨C, D, c, d, ok⟩ := sep _ _ ((fixed _).mp hf) ((fixed _).mp hb) bad
  exact ⟨C, D, (fixed C).mpr c, (fixed D).mpr d, ok⟩

include fit in
/-- Deciding the indicated opens already suffices to observe every
report generated by their continuous indicator prices. -/
theorem tests_le_of_decides (s : ReportFamily J S) {ι : Type v} {E : ι → X} {L : Set ι}
    (dec : ∀ i ∈ L, ReportFamily.Decides J S (E i)) : tests μ fit E L ⊆ S := by
  intro F h
  change Test fit (requests μ E L) F at h
  induction h with
  | old U => exact s.old U
  | meet _ _ x y => exact s.inf x y
  | union _ _ x y => exact s.sup x y
  | join f _ ih => exact s.join f ih
  | read i W =>
    obtain ⟨D, d, c⟩ := dec i.val i.property
    let C : Clopen H := ⟨_, _, c⟩
    have e : price fit (requests μ E L i) = C.χ :=
      Version.unique fit (faithful μ fit) (price_spec fit _)
        (event_version _ _ (E i.val) c)
    obtain ⟨U, u⟩ := char_slice J C (.inl rfl) W
    obtain ⟨V, v⟩ := char_slice J C (.inr rfl) W
    rw [e, ← inf_top_eq (C.χ W), ← C.isCompl'.sup_eq_top, inf_sup_left, u, v]
    exact s.sup (s.inf (s.old U) (s.old _)) (s.inf (s.old V) d)

include fit in
/-- The original measured reports form the bottom refinement, including
when the valuation on X has null differences. -/
theorem original (μ : SigmaValuation X) [IsFiniteValuation μ] :
    Refinement μ fit (Set.range (embed μ fit)) := by
  let p : Presentation μ (mass μ fit) := {
    map := embed μ fit
    mass := mass_embed μ fit
    faithful := faithful μ fit
    boolean := hull_boolean fit
    generates := by
      intro P old comp join F
      obtain ⟨U, V, c, rfl⟩ := (hull_covers fit).normal_form
        (faithful μ fit) (complemented μ fit) F
      exact join V fun i => comp _ _ (c i) (old (U i)) }
  exact ⟨Set.Subset.rfl, p.observation, ⟨X, _, μ, inferInstance, fit, p, rfl⟩,
    fun _ => p.interior_eq_iff⟩

include fit in
theorem Refinement.separatesAt (ref : Refinement μ fit S) {A : H} (a : A ∈ S) :
    SeparatesAt S A := by
  intro Z bad
  obtain ⟨I, fixed⟩ := family_interior fit (ref.family fit)
  obtain ⟨C, D, c, d, full, out, cap⟩ :=
    ref.separates fit a ((fixed _).mp (I.idem Z)) (fun le => bad (le.trans (I.le Z)))
  exact ⟨C, D, c, d, full, fun le => out (I.greatest ((fixed _).mpr d) le),
    cap.trans (I.le Z)⟩

include fit in
/-- Relative separation from an old trace outside E. -/
theorem separate_trace {W B E : H} {V : X} (eq : W ⊔ E = J V ⊔ E)
    (trimE : E ⊓ W ≤ B) (bad : ¬ W ≤ B) :
    ∃ C D : X, W ⊔ (E ⊔ J C) = ⊤ ∧ ¬ J D ⊓ W ≤ B ∧
      (J D ⊓ W) ⊓ (E ⊔ J C) ≤ B := by
  have trim (R : H) (h : R ≤ B ⊔ E) : R ⊓ W ≤ B := by
    apply (inf_le_inf_right W h).trans
    rw [inf_sup_right]
    exact sup_le inf_le_left trimE
  have outside : ¬ J V ≤ B ⊔ E := by
    intro le
    have ww := trim W ((le_sup_left.trans eq.le).trans (sup_le le le_sup_right))
    exact bad (by simpa using ww)
  obtain ⟨_, _, ⟨C, rfl⟩, ⟨D, rfl⟩, top, out, cap⟩ :=
    (original fit μ).separatesAt fit (Set.mem_range_self _) _ outside
  have full : W ⊔ (E ⊔ J C) = ⊤ := by
    rw [← sup_assoc, eq, sup_right_comm, top, top_sup_eq]
  refine ⟨C, D, full, ?_, ?_⟩
  · intro h
    apply out
    rw [← inf_top_eq (J D), ← full, inf_sup_left, inf_sup_left]
    exact sup_le (h.trans le_sup_left) (sup_le (inf_le_right.trans le_sup_right) cap)
  rw [inf_sup_left, inf_right_comm, inf_right_comm (J D) W (J C)]
  exact sup_le (trim _ (inf_le_right.trans le_sup_right)) (trim _ cap)

/-- Keep just the reports of S whose restrictions outside E are old. -/
def RestrictTrace (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X)
    (S : Set (Hull μ fit)) (E : Hull μ fit) : Set (Hull μ fit) :=
  {F | F ∈ S ∧ ∃ V : X, F ⊔ E = embed μ fit V ⊔ E}

include fit in
theorem restrict_family (s : ReportFamily J S) (E : H) :
    ReportFamily J (RestrictTrace μ fit S E) := by
  refine ⟨fun V => ⟨s.old V, V, rfl⟩, ?_, ?_⟩
  · rintro F G ⟨f, U, u⟩ ⟨g, V, v⟩
    exact ⟨s.inf f g, U ⊓ V, by rw [map_inf, sup_inf_right, u, v, ← sup_inf_right]⟩
  intro f hf
  choose V h using fun i => (hf i).2
  exact ⟨s.join _ (fun i => (hf i).1), σSup V, by
    rw [SigmaFrameHom.map_σSup, σSup_sup_eq, funext h, ← σSup_sup_eq]⟩

include fit in
/-- Forgetting all new distinctions on a relatively closed region
preserves representability. The region need not be old. -/
theorem Refinement.restrictTrace (ref : Refinement μ fit S) {E : H} (e : E ∈ S) :
    Refinement μ fit (RestrictTrace μ fit S E) := by
  have s := ref.family fit
  have t := restrict_family fit s E
  apply Refinement.of_separates fit t
  intro A B a b bad
  by_cases inside : E ⊓ A ≤ B
  · obtain ⟨V, eq⟩ := a.2
    obtain ⟨C, D, good⟩ := separate_trace fit eq inside bad
    have mem : E ∈ RestrictTrace μ fit S E :=
      ⟨e, ⊥, by rw [SigmaFrameHom.map_bot, bot_sup_eq, sup_idem]⟩
    exact ⟨_, _, t.sup mem (t.old C), t.inf (t.old D) a, good⟩
  obtain ⟨C, D, c, d, full, out, cap⟩ :=
    ref.separates fit (s.inf e a.1) b.1 inside
  have top : E ⊔ C = ⊤ := top_unique (full.ge.trans (sup_le_sup_right inf_le_left C))
  refine ⟨C, D ⊓ E, ⟨c, ⊤, ?_⟩, ⟨s.inf d e, ⊥, ?_⟩,
    top_unique (full.ge.trans (sup_le_sup_right inf_le_right C)), ?_, ?_⟩
  · rw [sup_comm, top, SigmaFrameHom.map_top, top_sup_eq]
  · rw [SigmaFrameHom.map_bot, bot_sup_eq, sup_eq_right.mpr inf_le_right]
  · intro le
    apply out
    rw [← inf_top_eq D, ← top, inf_sup_left]
    exact sup_le le cap
  exact (inf_le_inf_right _ inf_le_left).trans cap

end TailLaw
end
end LocaleLean.Integration
