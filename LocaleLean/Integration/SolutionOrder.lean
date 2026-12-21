/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ScheduleBounds

/-! # The cofinal type of solutions for clopen alarms

Use reverse inclusion of reports, so an upper bound is a common
coarsening. When all rows are individually available and promotion
fails on a countably based observer, this order is Tukey equivalent
to eventual domination on the Baire space. The comparison works also
within any positive budget on the mean integer label.
-/

namespace LocaleLean.Integration
open SigmaValuation Conditioning Filter
open SigmaSublocale (IsFitted)
noncomputable section
universe u v w

/-- A Galois–Tukey reduction between two binary relations. -/
def TukeyLE {α : Type u} {β : Type v} (R : α → α → Prop) (S : β → β → Prop) : Prop :=
  ∃ (f : α → β) (g : β → α), ∀ x y, S (f x) y → R x (g y)

/-- Mutual reducibility. The maps need not be inverses. -/
def TukeyEquiv {α : Type u} {β : Type v} (R : α → α → Prop) (S : β → β → Prop) : Prop :=
  TukeyLE R S ∧ TukeyLE S R

namespace TukeyEquiv
variable {α : Type u} {β : Type v} {R : α → α → Prop} {S : β → β → Prop}

/-- Equality of the possible index types for dominating families. -/
theorem dominating (h : TukeyEquiv R S) (ι : Type w) :
    (∃ a : ι → α, ∀ x, ∃ i, R x (a i)) ↔ (∃ b : ι → β, ∀ y, ∃ i, S y (b i)) := by
  obtain ⟨⟨f, g, fg⟩, ⟨p, q, pq⟩⟩ := h
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => q (a i), fun y => ?_⟩
    obtain ⟨i, le⟩ := ha (p y)
    exact ⟨i, pq _ _ le⟩
  rintro ⟨b, hb⟩
  refine ⟨fun i => g (b i), fun x => ?_⟩
  obtain ⟨i, le⟩ := hb (f x)
  exact ⟨i, fg _ _ le⟩

/-- Equality of the possible index types for unbounded families. -/
theorem unbounded (h : TukeyEquiv R S) (ι : Type w) :
    (∃ a : ι → α, ¬ ∃ x, ∀ i, R (a i) x) ↔ (∃ b : ι → β, ¬ ∃ y, ∀ i, S (b i) y) := by
  obtain ⟨⟨f, g, fg⟩, ⟨p, q, pq⟩⟩ := h
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fun i => f (a i), fun ⟨y, dom⟩ => ha ⟨g y, fun i => fg _ _ (dom i)⟩⟩
  rintro ⟨b, hb⟩
  exact ⟨fun i => p (b i), fun ⟨x, dom⟩ => hb ⟨q x, fun i => pq _ _ (dom i)⟩⟩

end TukeyEquiv

namespace TailLaw
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  (fit : IsFitted X) (faith : Random.IsFaithful μ) {A : ℕ → ℕ → X}
  (anti : ∀ k, Antitone (A k)) (cl : ∀ k n, IsComplemented (A k n))
  (rows : ∀ k, Deadlines SigmaFrameHom.id (A k)) (basis : Certification.HasBasis X)
  (fails : ¬ Solves μ fit A (Set.range (embed μ fit)))
  {ε : ℝ} (he : 0 < ε) {P : Set (Hull μ fit) → Prop}
  (family : ∀ S, P S → ReportFamily (embed μ fit) S)
  (accept : ∀ S, Cheap μ fit ε S → P S)

local notation "H" => Hull μ fit
local notation "J" => embed μ fit

/-- The relational system whose responses are weaker solutions of a
specified class. Reverse inclusion is intentional. -/
def Coarsens (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X)
    (A : ℕ → ℕ → X) (P : Set (Hull μ fit) → Prop)
    (S T : {S | P S ∧ Solves μ fit A S}) : Prop := T.val ⊆ S.val

/-- Eventual domination of natural-number schedules. -/
def Dominates (f g : ℕ → ℕ) : Prop := f ≤ᶠ[atTop] g

include fit faith anti cl rows he family accept in
/-- From a bound on schedules produce a single solution below every
observer admitting that bound. No hypothesis on the size of a basis. -/
theorem coarsens_le_domination : TukeyLE (Coarsens μ fit A P) Dominates := by
  let C := {S | P S ∧ Solves μ fit A S}
  choose f ok using fun a : C => a.property.2.admits fit anti
  have null := (null_iff_off fit anti).mpr (small_off fit faith anti rows)
  have below (g : ℕ → ℕ) : ∃ T : C, ∀ a : C, Dominates (f a) g → T.val ⊆ a.val := by
    let I := {a : C // Dominates (f a) g}
    let S (i : I) := i.val.val
    have fam (i : I) : ReportFamily J (S i) := family _ i.val.property.1
    have dec (i : I) (k n) : ReportFamily.Decides J (S i) (A k n) := by
      obtain ⟨V, c⟩ := cl k n
      exact ⟨_, (fam i).old V, map_compl_pair J c⟩
    obtain ⟨T, cost, good, sub⟩ := cheap_of_schedule fit anti fam dec null
      (g := g) (fun i => (ok i.val).relax fit anti i.property) he
    exact ⟨⟨T, accept _ cost, good⟩, fun a le => sub ⟨a, le⟩⟩
  choose t ht using below
  exact ⟨f, t, fun a g le => ht g a le⟩

include fit faith anti rows basis fails he accept in
/-- Conversely every rate is forced, up to the fixed finite maxima in
the lower bound theorem. This direction needs no clopenness assumption. -/
theorem domination_le_coarsens : TukeyLE Dominates (Coarsens μ fit A P) := by
  let C := {S | P S ∧ Solves μ fit A S}
  choose f ok using fun a : C => a.property.2.admits fit anti
  obtain ⟨K, slow⟩ := slow_schedules fit faith anti rows basis fails
  choose T cost good bound using fun h => slow h ε he
  refine ⟨fun h => ⟨T h, accept _ (cost h), good h⟩, fun a => collect K (f a), ?_⟩
  intro h a sub
  exact (bound h _ ((ok a).mono fit sub)).mono fun _ lt => lt.le

include fit faith anti cl rows basis fails he family accept in
/-- The exact cofinal type, uniformly for all observers, fitted observers,
and the integer displays in any fixed positive mean budget. -/
theorem solution_order : TukeyEquiv (Coarsens μ fit A P) Dominates :=
  ⟨coarsens_le_domination fit faith anti cl rows he family accept,
    domination_le_coarsens fit faith anti rows basis fails he accept⟩

include fit faith anti cl rows basis fails in
theorem fitted_solution_order :
    TukeyEquiv (Coarsens μ fit A (Refinement μ fit)) Dominates :=
  solution_order fit faith anti cl rows basis fails (show (0 : ℝ) < 1 by norm_num)
    (fun _ r => r.family fit) (fun _ c => c.refinement fit)

include fit faith anti cl rows basis fails he in
theorem cheap_solution_order :
    TukeyEquiv (Coarsens μ fit A (Cheap μ fit ε)) Dominates :=
  solution_order fit faith anti cl rows basis fails he
    (fun _ c => (c.refinement fit).family fit) (fun _ c => c)

end TailLaw
end
end LocaleLean.Integration
