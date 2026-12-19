/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TaskObservers
import LocaleLean.Integration.ObserverFrame

/-! # Comparing tasks by all the observers that solve them

A task can be enlarged by covering each good event relatively by old
tests. This operation is a nucleus on the frame of lower sets. For
feasible tasks it computes implication across all fitted observers.
In the opposite direction, individually solvable binary menus suffice
to compare fitted observers.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning ReportFamily TailLaw
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {B : Type u} [SigmaFrame B] {P Q S T : Set B}

/-- Availability of a binary menu with validity in the ambient algebra. -/
def Binary (S : Set B) (A C : B) := Solves (either A C) S

theorem binary_of_pair {A C : B} (cov : A ⊔ C = ⊤) (a : A ∈ S) (c : C ∈ S) :
    Binary S A C := either_solves cov a c

/-- If the second observer solves the binary menu, the observable part
of A in that observer already covers together with C. -/
theorem Binary.cover {A C Z : B} (h : Binary T A C)
    (bound : ∀ W ∈ T, W ≤ A → W ≤ Z) : Z ⊔ C = ⊤ := by
  obtain ⟨W, cov, good⟩ := h
  refine top_unique (cov.ge.trans (σSup_le _ _ fun i => ?_))
  rcases (good i).2 with a | c
  · exact (bound _ (good i).1 a).trans le_sup_left
  exact c.trans le_sup_right

section Measured
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  (fit : IsFitted X) {S T : Set (Hull μ fit)}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

/-- The binary menu outcomes recover every bound on certifiable
evidence for an arbitrary validity event A. -/
theorem binary_bounds (s : Refinement μ fit S) (A Z : H) :
    (∀ W ∈ S, W ≤ A → W ≤ Z) ↔ ∀ C, Binary S A C → Z ⊔ C = ⊤ := by
  refine ⟨fun bound C ok => ok.cover bound, fun h W w sub => ?_⟩
  by_contra bad
  obtain ⟨C, D, c, _, cov, out, small⟩ := s.separatesAt fit w _ bad
  have ok : Binary S A C := by
    obtain ⟨U, full, good⟩ := either_solves cov w c
    exact ⟨U, full, fun i => ⟨(good i).1, (good i).2.imp (·.trans sub) id⟩⟩
  apply out
  rw [← inf_top_eq D, ← h C ok, inf_sup_left]
  exact sup_le inf_le_right small

theorem box_le_iff_binary (s : Refinement μ fit S) (I : ObservationInterior H)
    (fixed : ∀ F, I.box F = F ↔ F ∈ S) (A Z : H) :
    I.box A ≤ Z ↔ ∀ C, Binary S A C → Z ⊔ C = ⊤ := by
  rw [← binary_bounds fit s]
  exact ⟨fun le W w sub => (I.greatest ((fixed W).mpr w) sub).trans le,
    fun h => h _ ((fixed _).mp (I.idem _)) (I.le _)⟩

/-- Recover an observable event by its binary covers. Only the observer
being tested for inclusion has to be fitted. -/
theorem report_of_binary (s : Refinement μ fit S) (t : ReportFamily J T)
    {A : H} (a : A ∈ S) (yes : ∀ C ∈ S, A ⊔ C = ⊤ → Binary T A C) : A ∈ T := by
  obtain ⟨I, eq⟩ := family_interior fit t
  apply (eq _).mp
  apply le_antisymm (I.le _)
  by_contra bad
  obtain ⟨C, D, c, _, cov, out, small⟩ := s.separatesAt fit a _ bad
  have full := (yes C c cov).cover fun W w le => I.greatest ((eq W).mpr w) le
  apply out
  rw [← inf_top_eq D, ← full, inf_sup_left]
  exact sup_le inf_le_right small

theorem observer_le_iff_binary (s : Refinement μ fit S) (t : ReportFamily J T) :
    S ⊆ T ↔ ∀ A C, Binary S A C → Binary T A C := by
  refine ⟨fun le _ _ ok => Solves.mono ok le, fun h A a => ?_⟩
  exact report_of_binary fit s t a fun C c cov => h A C (binary_of_pair cov a c)

theorem observer_le_iff_tasks (s : Refinement μ fit S) (t : ReportFamily J T) :
    S ⊆ T ↔ ∀ P, IsLowerSet P → Solves P S → Solves P T :=
  ⟨fun le _ _ ok => ok.mono le,
    fun h => (observer_le_iff_binary fit s t).mpr fun A C => h _ (either_lower A C)⟩

end Measured

variable {X : Type u} [SigmaFrame X] (b : X →σ B)

/-- Restrict the old reports to D. They already suffice there for P. -/
def saturate (P : Set B) : Set B :=
  {D | ∃ U : ℕ → X, D ≤ b (σSup U) ∧ ∀ i, b (U i) ⊓ D ∈ P}

theorem saturate_mono (le : P ⊆ Q) : saturate b P ⊆ saturate b Q := by
  rintro _ ⟨U, cov, good⟩
  exact ⟨U, cov, fun i => le (good i)⟩

theorem saturate_lower (down : IsLowerSet P) : IsLowerSet (saturate b P) := by
  rintro D E le ⟨U, cov, good⟩
  exact ⟨U, le.trans cov, fun i => down (inf_le_inf_left _ le) (good i)⟩

theorem le_saturate (P : Set B) : P ⊆ saturate b P := by
  intro D d
  refine ⟨fun _ => ⊤, by rw [σSup_const, b.map_top]; exact le_top, fun _ => ?_⟩
  rwa [b.map_top, top_inf_eq]

theorem flatten (f : ℕ → ℕ → B) :
    σSup (fun n : ℕ => f n.unpair.1 n.unpair.2) = σSup (fun i => σSup (f i)) := by
  apply le_antisymm
  · exact σSup_le _ _ fun n =>
      (le_σSup _ n.unpair.2).trans (le_σSup (fun i => σSup (f i)) n.unpair.1)
  apply σSup_le
  intro i
  apply σSup_le
  intro j
  simpa only [Nat.unpair_pair] using le_σSup (fun n : ℕ => f n.unpair.1 n.unpair.2) (Nat.pair i j)

theorem saturate_idem (P : Set B) : saturate b (saturate b P) = saturate b P := by
  refine Set.Subset.antisymm ?_ (le_saturate b _)
  rintro D ⟨U, cov, ok⟩
  choose V cover good using ok
  let f (i j) := U i ⊓ V i j
  refine ⟨fun n => f n.unpair.1 n.unpair.2, ?_, fun n => ?_⟩
  · rw [b.map_σSup, flatten (fun i j => b (f i j))]
    rw [← inf_eq_right.mpr cov, b.map_σSup, SigmaFrame.σSup_inf_eq]
    apply σSup_le_σSup
    intro i
    have eq (j) : b (f i j) = b (U i) ⊓ b (V i j) := b.map_inf _ _
    rw [funext eq, ← SigmaFrame.inf_σSup_eq, ← b.map_σSup]
    exact le_inf inf_le_left (cover i)
  dsimp only [f]
  rw [b.map_inf, inf_comm (b (U _)), inf_assoc]
  exact good _ _

theorem saturate_inf (p : IsLowerSet P) (q : IsLowerSet Q) :
    saturate b (P ∩ Q) = saturate b P ∩ saturate b Q := by
  refine Set.Subset.antisymm (Set.subset_inter (saturate_mono b Set.inter_subset_left)
    (saturate_mono b Set.inter_subset_right)) ?_
  rintro D ⟨⟨U, left, h⟩, ⟨V, right, k⟩⟩
  apply (saturate_idem b _).le
  refine ⟨U, left, fun i => ⟨V, inf_le_right.trans right, fun j => ⟨p inf_le_right (h i), ?_⟩⟩⟩
  exact q (inf_le_inf_left _ inf_le_right) (k j)

/-- The frame of local sufficiency conditions as a sublocale of the
frame of all downward closed families of events. -/
def taskNucleus : Nucleus (LowerSet B) where
  toFun P := ⟨saturate b P, saturate_lower b P.lower⟩
  map_inf' P Q := LowerSet.ext (saturate_inf b P.lower Q.lower)
  idempotent' P := (saturate_idem b P).le
  le_apply' P := le_saturate b P

/-- Any observable cover by relatively answerable patches may be
refined once to give genuine answers. -/
theorem solves_saturate (s : ReportFamily b S) : Solves (saturate b P) S ↔ Solves P S := by
  constructor
  · rintro ⟨W, cov, ok⟩
    choose U large good using fun i => (ok i).2
    let f (i j) := b (U i j) ⊓ W i
    refine ⟨fun n => f n.unpair.1 n.unpair.2, ?_, fun n =>
      ⟨s.inf (s.old _) (ok _).1, good _ _⟩⟩
    have eq (i) : σSup (f i) = W i := by
      dsimp only [f]
      rw [← SigmaFrame.σSup_inf_eq, ← b.map_σSup, inf_eq_right.mpr (large i)]
    rw [flatten f, funext eq, cov]
  rintro ⟨W, cov, ok⟩
  exact ⟨W, cov, fun i => ⟨(ok i).1, le_saturate b P (ok i).2⟩⟩

theorem saturate_of_chart (q : IsLowerSet Q) (ok : Solves Q S) :
    charts b S ⊆ saturate b Q := by
  rintro D tr
  obtain ⟨W, cov, good⟩ := ok
  choose U e using fun i => tr _ (good i).1
  refine ⟨U, ?_, fun i => q (by rw [← e i]; exact inf_le_left) (good i).2⟩
  have sub : σSup W ⊓ D ≤ b (σSup U) := by
    rw [SigmaFrame.σSup_inf_eq, b.map_σSup]
    exact σSup_le_σSup fun i => (e i).le.trans inf_le_left
  rwa [cov, top_inf_eq] at sub

theorem implication_by_labels (bool : ComplementedLattice B)
    (p : IsLowerSet P) (q : IsLowerSet Q) (possible : Solves P Set.univ) :
    (∀ T, ByLabel b P T → Solves Q T) ↔ P ⊆ saturate b Q := by
  constructor
  · intro h D d
    obtain ⟨T, label, _, traces⟩ := isolate_label b bool p possible d
    exact saturate_of_chart b q (h T label) (((polarity b).mpr traces) rfl)
  intro sub T t
  obtain ⟨W, cov, ok⟩ := t.solves
  exact (solves_saturate b t.decisions.1).mp ⟨W, cov, fun i => ⟨(ok i).1, sub (ok i).2⟩⟩

theorem charts_saturated (S : Set B) :
    saturate b (charts b S) = charts b S := by
  refine Set.Subset.antisymm ?_ (le_saturate _ _)
  rintro D ⟨U, cov, ok⟩ F f
  choose V e using fun i => ok i _ f
  refine ⟨σSup (fun i => V i ⊓ U i), ?_⟩
  have all : σSup (fun i => b (U i) ⊓ D) = D := by
    rw [← SigmaFrame.σSup_inf_eq, ← b.map_σSup, inf_eq_right.mpr cov]
  calc
    F ⊓ D = F ⊓ σSup (fun i => b (U i) ⊓ D) := congrArg _ all.symm
    _ = _ := by
      rw [SigmaFrame.inf_σSup_eq, b.map_σSup, SigmaFrame.σSup_inf_eq]
      apply congrArg σSup
      funext i
      rw [e i, b.map_inf, inf_assoc]

theorem traces_saturate (P : Set B) :
    traces b (saturate b P) = traces b P := by
  refine Set.Subset.antisymm (fun _ h D d => h D (le_saturate _ _ d)) ?_
  apply (polarity b).mp
  exact (saturate_mono b ((polarity b).mpr Set.Subset.rfl)).trans (charts_saturated b _).le

theorem saturate_le_iff : saturate b P ⊆ saturate b Q ↔ P ⊆ saturate b Q :=
  ⟨(le_saturate b P).trans, fun h => (saturate_mono b h).trans (saturate_idem b Q).le⟩

theorem solves_of_le (le : P ⊆ saturate b Q) (s : ReportFamily b S)
    (ok : Solves P S) : Solves Q S := by
  obtain ⟨W, cov, good⟩ := ok
  exact (solves_saturate b s).mp ⟨W, cov, fun i => ⟨(good i).1, le (good i).2⟩⟩

theorem saturate_eq_charts (p : IsLowerSet P) (ok : Solves P (traces b P)) :
    saturate b P = charts b (traces b P) :=
  Set.Subset.antisymm ((polarity b).mpr (traces_saturate b _).ge) (saturate_of_chart b p ok)

section Relative
variable {Y : Type u} [SigmaFrame Y] {μ : SigmaValuation Y} [IsFiniteValuation μ]
  (fit : IsFitted Y)
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

/-- Compare two problems without quantifying over observers. The first
problem must be feasible to avoid vacuous implication. -/
theorem implication_iff {P Q : Set H} (p : IsLowerSet P) (q : IsLowerSet Q)
    (ok : Solves P Set.univ) :
    (∀ S, Refinement μ fit S → Solves P S → Solves Q S) ↔ P ⊆ saturate J Q := by
  refine ⟨fun h => (implication_by_labels J (hull_boolean fit) p q ok).mp
    (fun T t => h T (t.decisions.refinement fit) t.solves), ?_⟩
  exact fun le _ s => solves_of_le J le (s.family fit)

theorem equivalent_iff {P Q : Set H} (p : IsLowerSet P) (q : IsLowerSet Q)
    (ok : Solves P Set.univ) (yes : Solves Q Set.univ) :
    (∀ S, Refinement μ fit S → (Solves P S ↔ Solves Q S)) ↔
    saturate J P = saturate J Q := by
  constructor
  · intro h
    exact Set.Subset.antisymm
      ((saturate_le_iff J).mpr ((implication_iff fit p q ok).mp fun S r => (h S r).mp))
      ((saturate_le_iff J).mpr ((implication_iff fit q p yes).mp fun S r => (h S r).mpr))
  intro e S r
  rw [← solves_saturate J (r.family fit), e, solves_saturate J (r.family fit)]

theorem least_iff_charts {P S : Set H} (p : IsLowerSet P) :
    IsLeast {T | Refinement μ fit T ∧ Solves P T} S ↔
      Induced fit S ∧ saturate J P = charts J S := by
  constructor
  · intro h
    refine ⟨⟨P, p, h⟩, ?_⟩
    obtain ⟨rfl, _, ok⟩ := (least_trace_iff fit p).mp h
    exact saturate_eq_charts J p ok
  rintro ⟨ind, eq⟩
  obtain ⟨s, ok⟩ := (induced_iff fit).mp ind
  refine ⟨⟨s, (solves_saturate J (s.family fit)).mp (eq.symm ▸ ok)⟩, fun {_} h => ?_⟩
  exact ((polarity J).mp ((le_saturate J P).trans eq.le)).trans
    (forced (h.1.family fit) h.2)

end Relative

theorem solves_iff_top (P : Set B) :
    Solves P (Set.range b) ↔ ⊤ ∈ saturate b P := by
  constructor
  · rintro ⟨W, cov, good⟩
    choose U e using fun i => (good i).1
    refine ⟨U, ?_, fun i => by rw [e i, inf_top_eq]; exact (good i).2⟩
    rw [b.map_σSup, funext e, cov]
  rintro ⟨U, cov, good⟩
  refine ⟨fun i => b (U i), ?_, fun i => ⟨Set.mem_range_self (U i), ?_⟩⟩
  · rwa [← b.map_σSup, eq_top_iff]
  simpa only [inf_top_eq] using good i

theorem nucleus_le {Y : Type u} [SigmaFrame Y] (c : Y →σ B)
    (sub : Set.range b ⊆ Set.range c) : taskNucleus b ≤ taskNucleus c := by
  choose f eq using fun U => sub (Set.mem_range_self U)
  rintro P D ⟨U, cov, good⟩
  refine ⟨fun n => f (U n), ?_, fun n => by rw [eq]; exact good n⟩
  rw [c.map_σSup, funext (fun n => eq (U n)), ← b.map_σSup]
  exact cov

/-- Two different presentations of one observer give the same nucleus. -/
theorem nucleus_eq {Y : Type u} [SigmaFrame Y] (c : Y →σ B)
    (eq : Set.range b = Set.range c) : taskNucleus b = taskNucleus c :=
  le_antisymm (nucleus_le b c eq.le) (nucleus_le c b eq.ge)

section Embedding
variable {Y Z : Type u} [SigmaFrame Y] [SigmaFrame Z]
  {μ : SigmaValuation X} [IsFiniteValuation μ] (fit : IsFitted X)
  {ν : SigmaValuation Y} {ρ : SigmaValuation Z} {a : X →σ Y} {d : X →σ Z}
  (R : HullPlacement μ fit ν a) (L : HullPlacement μ fit ρ d)

theorem nucleus_le_iff (fy : IsFitted Y) :
    taskNucleus R.map ≤ taskNucleus L.map ↔ R.reports ⊆ L.reports := by
  refine ⟨fun h => (observer_le_iff_binary fit (R.refinement fy) L.family).mpr ?_,
    nucleus_le _ _⟩
  intro A C ok
  exact (solves_iff_top L.map _).mpr
    (h ⟨_, either_lower A C⟩ ((solves_iff_top R.map _).mp ok))

end Embedding

end
end LocaleLean.Integration.EventTask
