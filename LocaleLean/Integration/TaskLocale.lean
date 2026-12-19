/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TaskImplication
import LocaleLean.SublocaleBridge.ClosedOpen

/-! # Weakest observers and open sublocales of the frame of tasks

An observer determines a nucleus on hereditary tasks. For a feasible
task P the meet, in all nuclei, of its solving observers is the open
restriction to P of the original observer. Existence of a weakest
observer is exactly representability of that restriction.
-/

open SigmaCompleteLattice
noncomputable section
universe u

namespace Nucleus
variable {L : Type u} [Order.Frame L] {n m : Nucleus L} {p : L}

theorem open_le_iff : Nucleus.open p ≤ n ↔ n p = ⊤ := by
  refine ⟨fun h => top_unique (by simpa only [open_apply, himp_self] using h p), ?_⟩
  intro e x
  change p ⇨ x ≤ n x
  calc
    p ⇨ x ≤ n (p ⇨ x) := n.le_apply
    _ = n ((p ⇨ x) ⊓ p) := by rw [n.map_inf, e, inf_top_eq]
    _ ≤ n x := n.monotone (by rw [himp_inf_self]; exact inf_le_left)

/-- A comparison with the nucleus of a relatively open sublocale. -/
theorem le_sup_open_iff : m ≤ n ⊔ Nucleus.open p ↔ ∀ x, m x ⊓ p ≤ n x := by
  rw [(isCompl_closed_open p).le_sup_right_iff_inf_left_le]
  constructor
  · intro h x
    exact (inf_le_inf_left (m x) (le_sup_left (a := p) (b := x))).trans (h x)
  intro h x
  change m x ⊓ (p ⊔ x) ≤ n x
  rw [inf_sup_left]
  exact sup_le (h x) (inf_le_right.trans n.le_apply)

theorem open_inf (a b : L) :
    Nucleus.open (a ⊓ b) = Nucleus.open a ⊔ Nucleus.open b := by
  apply eq_of_forall_ge_iff
  intro n
  rw [sup_le_iff, open_le_iff, open_le_iff, open_le_iff, n.map_inf, inf_eq_top_iff]

end Nucleus

namespace LocaleLean.Integration.EventTask
open SigmaValuation Conditioning TailLaw ReportFamily
open SigmaSublocale (IsFitted)

variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

/-- The effect of a report family on local solvability of every task. -/
def logic (S : Observer μ fit) : Nucleus (LowerSet H) :=
  taskNucleus (family_interior fit (S.property.family fit)).choose.incl

theorem logic_eq (S : Observer μ fit) {Y : Type u} [SigmaFrame Y] (i : Y →σ H)
    (e : Set.range i = S.val) : logic S = taskNucleus i := by
  apply nucleus_eq
  rw [e]
  let I := (family_interior fit (S.property.family fit)).choose
  have f : ∀ F, I.box F = F ↔ F ∈ S.val :=
    (family_interior fit (S.property.family fit)).choose_spec
  ext F
  exact ⟨by rintro ⟨V, rfl⟩; exact (f _).mp V.property, fun h => ⟨⟨F, (f F).mpr h⟩, rfl⟩⟩

theorem logic_iff (S : Observer μ fit) (P : LowerSet H) (D : H) :
    D ∈ logic S P ↔
    ∃ W : ℕ → H, D ≤ σSup W ∧ ∀ i, W i ∈ S.val ∧ W i ⊓ D ∈ P := by
  obtain ⟨Y, _, i, _, e⟩ := report_range fit (S.property.family fit)
  rw [logic_eq S i e, ← e]
  change D ∈ saturate i P ↔ _
  constructor
  · rintro ⟨U, cov, ok⟩
    rw [i.map_σSup] at cov
    exact ⟨_, cov, fun n => ⟨Set.mem_range_self (U n), ok n⟩⟩
  rintro ⟨W, cov, ok⟩
  choose U eq using fun n => (ok n).1
  exact ⟨U, by rw [i.map_σSup, funext eq]; exact cov,
    fun n => by rw [eq n]; exact (ok n).2⟩

theorem logic_top (S : Observer μ fit) (P : LowerSet H) :
    logic S P = ⊤ ↔ Solves P S.val := by
  obtain ⟨Y, _, i, _, e⟩ := report_range fit (S.property.family fit)
  rw [logic_eq S i e, ← e, solves_iff_top, eq_top_iff]
  exact ⟨fun h => h (show (⊤ : H) ∈ (⊤ : LowerSet H) from trivial),
    fun h _ _ => (saturate_lower i P.lower) le_top h⟩

theorem logic_le_iff {S T : Observer μ fit} : logic S ≤ logic T ↔ S ≤ T := by
  constructor
  · intro h
    refine (observer_le_iff_tasks fit S.property (T.property.family fit)).mpr ?_
    intro P p ok
    rw [← show Solves (⟨P, p⟩ : LowerSet H) T.val ↔ Solves P T.val from Iff.rfl,
      ← logic_top]
    exact top_unique (((logic_top S ⟨P, p⟩).mpr ok).ge.trans (h _))
  intro le P D d
  obtain ⟨W, cov, ok⟩ := (logic_iff S P D).mp d
  exact (logic_iff T P D).mpr ⟨W, cov, fun i => ⟨le (ok i).1, (ok i).2⟩⟩

/-- Order embedding of observers into the frame of nuclei on hereditary tasks. -/
def embedding (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X) :
    Observer μ fit ↪o Nucleus (LowerSet (Hull μ fit)) where
  toFun := logic
  inj' _ _ e := le_antisymm (logic_le_iff.mp e.le) (logic_le_iff.mp e.ge)
  map_rel_iff' := logic_le_iff

theorem logic_bottom : logic (⊥ : Observer μ fit) = taskNucleus J :=
  logic_eq _ J (Observer.bottom_reports fit).symm

/-- Restrict the old task space to the open corresponding to P. -/
def request (fit : IsFitted X) (P : LowerSet (Hull μ fit)) :=
  taskNucleus (embed μ fit) ⊔ Nucleus.open P

theorem request_le_iff (S : Observer μ fit) (P : LowerSet H) :
    request fit P ≤ logic S ↔ Solves P S.val := by
  rw [request, sup_le_iff, ← logic_bottom, logic_le_iff, Nucleus.open_le_iff, logic_top]
  exact and_iff_right bot_le

/-- On a region with only old traces, extra observations cannot help
with any task restricted to that region. -/
theorem restrict_logic {D : H} {S : Observer μ fit} {Q : LowerSet H}
    (tr : S.val ⊆ traces J {D}) (d : D ∈ logic S Q) : D ∈ taskNucleus J Q := by
  obtain ⟨W, cov, ok⟩ := (logic_iff S Q D).mp d
  choose U eq using fun i => tr (ok i).1 D rfl
  refine ⟨U, ?_, fun i => by rw [← eq i]; exact (ok i).2⟩
  have e : σSup W ⊓ D = J (σSup U) ⊓ D := by
    rw [SigmaFrame.σSup_inf_eq, (J).map_σSup, SigmaFrame.σSup_inf_eq, funext eq]
  exact (inf_eq_right.mpr cov).ge.trans (e.le.trans inf_le_left)

/-- The open request is the greatest lower bound even when testing
only the sufficient integer disclosures. -/
theorem request_labels_iff {P : LowerSet H} (ok : Solves (P : Set H) Set.univ)
    (n : Nucleus (LowerSet H)) :
    n ≤ request fit P ↔ ∀ S : Observer μ fit, ByLabel J P S.val → n ≤ logic S := by
  refine ⟨fun h S a => h.trans ((request_le_iff S P).mpr a.solves), ?_⟩
  intro h
  apply Nucleus.le_sup_open_iff.mpr
  rintro Q D ⟨d, good⟩
  obtain ⟨T, label, _, tr⟩ := isolate_label J (hull_boolean fit) P.lower ok good
  let S : Observer μ fit := ⟨T, label.decisions.refinement fit⟩
  exact restrict_logic (S := S) tr (h S label Q d)

theorem request_glb {P : LowerSet H} (ok : Solves (P : Set H) Set.univ)
    (n : Nucleus (LowerSet H)) :
    n ≤ request fit P ↔ ∀ S : Observer μ fit, Solves P S.val → n ≤ logic S :=
  ⟨fun h S s => h.trans ((request_le_iff S P).mpr s),
    fun h => (request_labels_iff ok n).mpr fun S a => h S a.solves⟩

theorem request_eq_sInf {P : LowerSet H} (ok : Solves (P : Set H) Set.univ) :
    request fit P = sInf (logic '' {S : Observer μ fit | Solves P S.val}) := by
  apply eq_of_forall_le_iff
  intro n
  rw [request_glb ok, le_sInf_iff]
  exact ⟨by rintro h _ ⟨S, s, rfl⟩; exact h S s,
    fun h S s => h _ ⟨S, s, rfl⟩⟩

/-- A solver is least exactly when the abstract open restriction is
the observer's actual nucleus. No prior feasibility assumption. -/
theorem least_iff_open (S : Observer μ fit) (P : LowerSet H) :
    IsLeast {T | Refinement μ fit T ∧ Solves P T} S.val ↔
      logic S = request fit P := by
  constructor
  · rintro ⟨⟨_, solves⟩, least⟩
    have ok := solves.mono (Set.subset_univ _)
    exact le_antisymm ((request_glb (P := P) ok _).mpr
      fun T t => logic_le_iff.mpr (least ⟨T.property, t⟩))
      ((request_le_iff S P).mpr solves)
  intro e
  refine ⟨⟨S.property, (request_le_iff S P).mp e.ge⟩, ?_⟩
  rintro T ⟨t, h⟩
  exact show S ≤ (⟨T, t⟩ : Observer μ fit) from
    logic_le_iff.mp (e.le.trans ((request_le_iff ⟨T, t⟩ P).mpr h))

theorem induced_iff_open (S : Observer μ fit) :
    Induced fit S.val ↔ ∃ P : LowerSet H, logic S = request fit P := by
  constructor
  · rintro ⟨P, p, least⟩
    exact ⟨⟨P, p⟩, (least_iff_open S _).mp least⟩
  rintro ⟨P, e⟩
  exact ⟨P, P.lower, (least_iff_open S P).mpr e⟩

theorem old_bounds (A Z : H) :
    A ≤ Z ↔ ∀ U, A ⊔ J U = ⊤ → Z ⊔ J U = ⊤ := by
  refine ⟨fun le U cov => top_unique (cov.ge.trans (sup_le_sup_right le _)), fun h => ?_⟩
  obtain ⟨U, W, c, eq⟩ := (hull_covers fit).normal_form (faithful μ fit)
    (complemented μ fit) A
  rw [← eq]
  apply σSup_le
  intro i
  have full := h (U i) (top_unique ((c i).symm.sup_eq_top.ge.trans
    (sup_le_sup_right ((le_σSup W i).trans eq.le) _)))
  exact (top_inf_eq _).ge.trans ((c i).symm.inf_left_le_of_le_sup_right full.ge)

theorem relative_binary_old {Y : Type u} [SigmaFrame Y] (t : Y →σ H)
    {T : Set H} (fam : ReportFamily J T) (e : Set.range t = T) (A D : H) :
    (∀ U, A ⊔ J U = ⊤ → D ∈ saturate t (either A (J U))) ↔
      ∃ V, A ⊓ D = t V ⊓ D := by
  constructor
  · intro h
    obtain ⟨I, fixed⟩ := family_interior fit fam
    obtain ⟨E, c⟩ := (hull_boolean fit).exists_isCompl D
    let V := I.box (A ⊔ E)
    have test : V ∈ Set.range t := e.symm ▸ ((fixed _).mp (I.idem _))
    have le : A ≤ V ⊔ E := by
      apply (old_bounds _ _).mpr
      intro L cov
      obtain ⟨U, large, good⟩ := h L cov
      have sub : D ≤ V ⊔ J L := by
        rw [← inf_eq_right.mpr large, t.map_σSup, SigmaFrame.σSup_inf_eq]
        refine σSup_le _ _ fun i => ?_
        rcases good i with yes | no
        · have w : t (U i) ∈ T := e ▸ Set.mem_range_self (U i)
          have small : t (U i) ≤ V := I.greatest ((fixed _).mpr w)
            (c.le_sup_right_iff_inf_left_le.mpr yes)
          exact inf_le_left.trans (small.trans le_sup_left)
        exact no.trans le_sup_right
      rw [sup_right_comm]
      exact top_unique (c.sup_eq_top.ge.trans (sup_le_sup_right sub _))
    obtain ⟨U, eq⟩ := test
    refine ⟨U, ?_⟩
    rw [eq]
    exact le_antisymm
      (le_inf (c.le_sup_right_iff_inf_left_le.mp le) inf_le_right)
      (le_inf (c.le_sup_right_iff_inf_left_le.mp (I.le _)) inf_le_right)
  rintro ⟨V, eq⟩ U cov
  obtain ⟨L, l⟩ := (show J U ∈ Set.range t from e.symm ▸ fam.old U)
  have full : D ≤ t V ⊔ t L := by
    rw [l, ← top_inf_eq D, ← cov, inf_sup_right, eq]
    exact sup_le_sup inf_le_left inf_le_left
  rw [← t.map_sup, sup_eq_σSup] at full
  refine ⟨_, full, ?_⟩
  rintro (_ | i)
  · exact .inl (eq.ge.trans inf_le_left)
  exact .inr (inf_le_left.trans l.le)

section Compare
variable {Y : Type u} [SigmaFrame Y] {S T : Observer μ fit}

/-- A loss of evidence on an arbitrary region is detected there by a
binary menu. Outside the region any answer is allowed. -/
theorem local_binary (t : Y →σ H) (e : Set.range t = T.val)
    {D A : H}
    (h : ∀ C ∈ S.val, A ⊔ C = ⊤ → D ∈ saturate t (either A C)) :
    ∃ V, A ⊓ D = t V ⊓ D := by
  exact (relative_binary_old t (T.property.family fit) e A D).mp
    fun U => h _ (S.property.1 (Set.mem_range_self U))

/-- Compare with a relative open restriction, even for an infeasible
task. Against any observer, this tests exactly for old traces. -/
theorem le_relative_iff (t : Y →σ H) (e : Set.range t = T.val) (P : LowerSet H) :
    logic S ≤ logic T ⊔ Nucleus.open P ↔ S.val ⊆ traces t P := by
  rw [logic_eq T t e, Nucleus.le_sup_open_iff]
  constructor
  · intro le A a D d
    refine local_binary (S := S) t e fun C c cov => ?_
    let Q : LowerSet H := ⟨either A C, either_lower A C⟩
    have full := (logic_top S Q).mpr (either_solves cov a c)
    exact le Q (show D ∈ logic S Q ⊓ P from ⟨by rw [full]; trivial, d⟩)
  rintro tr Q D ⟨hit, good⟩
  obtain ⟨W, cov, ok⟩ := (logic_iff S Q D).mp hit
  choose U eq using fun i => tr (ok i).1 D good
  refine ⟨U, ?_, fun i => by rw [← eq i]; exact (ok i).2⟩
  have h : σSup W ⊓ D = t (σSup U) ⊓ D := by
    rw [SigmaFrame.σSup_inf_eq, t.map_σSup, SigmaFrame.σSup_inf_eq, funext eq]
  exact (inf_eq_right.mpr cov).ge.trans (h.le.trans inf_le_left)

end Compare

theorem logic_le_request (S : Observer μ fit) (P : LowerSet H) :
    logic S ≤ request fit P ↔ S.val ⊆ traces J P := by
  rw [request, ← logic_bottom]
  exact le_relative_iff J (Observer.bottom_reports fit).symm P

/-- Joining fitted observers inside any report family stays inside it.
The upper bound itself need not be fitted. -/
theorem sup_subset {S T : Observer μ fit} {A : Set H} (a : ReportFamily J A)
    (s : S.val ⊆ A) (t : T.val ⊆ A) : (S ⊔ T).val ⊆ A := by
  let U : Observer μ fit := ⟨_, fitCore_refinement fit a⟩
  have le : S ⊔ T ≤ U :=
    sup_le (S.property.le_fitCore fit s) (T.property.le_fitCore fit t)
  exact fun _ h => fitCore_subset _ (le h)

/-- A least request can be made over any larger observer. This is
the join of the two actual observers and the join of their nuclei. -/
theorem change_base {S : Observer μ fit} {P : LowerSet H}
    (h : logic S = request fit P) (T : Observer μ fit) :
    logic (S ⊔ T) = logic T ⊔ Nucleus.open P := by
  obtain ⟨Y, _, i, _, e⟩ := report_range fit (T.property.family fit)
  apply le_antisymm
  · apply (le_relative_iff i e P).mpr
    have inc : Set.range J ⊆ Set.range i := e.symm ▸ T.property.1
    choose f eq using fun U => inc (Set.mem_range_self U)
    have a := trace_family i (P : Set H)
    have r : ReportFamily J (traces i P) :=
      ⟨fun U => eq U ▸ a.old (f U), a.inf, a.join⟩
    apply sup_subset r
    · intro A s D d
      obtain ⟨V, v⟩ := (logic_le_request S P).mp h.le s D d
      exact ⟨f V, by rw [eq]; exact v⟩
    rw [← e]
    rintro _ ⟨V, rfl⟩
    exact a.old V
  refine sup_le (logic_le_iff.mpr le_sup_right) ?_
  exact (show Nucleus.open P ≤ logic S by rw [h]; exact le_sup_right).trans
    (logic_le_iff.mpr le_sup_left)

theorem induced_sup {S T : Observer μ fit} (s : Induced fit S.val) (t : Induced fit T.val) :
    Induced fit (S ⊔ T).val := by
  obtain ⟨P, p⟩ := (induced_iff_open S).mp s
  obtain ⟨Q, q⟩ := (induced_iff_open T).mp t
  refine (induced_iff_open _).mpr ⟨Q ⊓ P, ?_⟩
  rw [change_base p, q, request, request, Nucleus.open_inf, sup_assoc]

theorem least_joint {S T : Observer μ fit} {P Q : LowerSet H}
    (p : IsLeast {R | Refinement μ fit R ∧ Solves P R} S.val)
    (q : IsLeast {R | Refinement μ fit R ∧ Solves Q R} T.val) :
    IsLeast {R | Refinement μ fit R ∧ Solves ((P ⊓ Q : LowerSet H) : Set H) R}
      (S ⊔ T).val := by
  rw [← sup_comm T S, least_iff_open, change_base ((least_iff_open T Q).mp q),
    (least_iff_open S P).mp p, request, request, Nucleus.open_inf, sup_assoc]

end LocaleLean.Integration.EventTask
end
