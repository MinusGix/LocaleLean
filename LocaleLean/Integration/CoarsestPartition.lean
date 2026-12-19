/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LabelPrice
import LocaleLean.Integration.BinaryPromotion

/-! # Tasks with a coarsest partition of answers

A coarsest partition exists exactly when good events cover and countable
unions of good events sharing a nonzero part are still good. Whenever
one exists, disclosing its label solves the task with exactly the forced
reports, regardless of the old observer. In particular this applies
when the answers to each question are mutually exclusive.
-/

namespace LocaleLean.Integration.EventTask
open SigmaValuation SigmaCompleteLattice Conditioning TailLaw ReportFamily
open SigmaSublocale (IsFitted)
noncomputable section
universe u v w
variable {B : Type u} [SigmaFrame B] {P : Set B}

/-- A sufficient partition coarser than every good event cover. -/
def Coarsest (P : Set B) (a : Set ℕ →σ B) : Prop :=
  (∀ i : ℕ, a {i} ∈ P) ∧ ∀ D ∈ P, ∃ i : ℕ, D ≤ a {i}

/-- Countable gluing with a nonzero common part. On a finite set this
reduces to closure under merging intersecting good blocks. -/
def Glues (P : Set B) : Prop :=
  ∀ D : B, D ≠ ⊥ → ∀ f : ℕ → B, (∀ i, D ≤ f i ∧ f i ∈ P) → σSup f ∈ P

theorem Coarsest.glues {a : Set ℕ →σ B} (h : Coarsest P a) (down : IsLowerSet P) : Glues P := by
  intro D ne f ok
  choose n sub using fun i => h.2 _ (ok i).2
  refine down (σSup_le _ _ ?_) (h.1 (n 0))
  intro i
  have same : n i = n 0 := by
    by_contra diff
    apply ne
    have dis : Disjoint (a {n i}) (a {n 0}) :=
      disjoint_iff.mpr (by rw [← a.map_inf, Set.disjoint_singleton.mpr diff |>.eq_bot, a.map_bot])
    exact bot_unique ((le_inf ((ok i).1.trans (sub i)) ((ok 0).1.trans (sub 0))).trans dis.le_bot)
  simpa only [same] using sub i

theorem Glues.merge (h : Glues P) {D E : B} (d : D ∈ P) (e : E ∈ P)
    (meet : ¬ Disjoint D E) : D ⊔ E ∈ P := by
  rw [sup_eq_σSup]
  apply h (D ⊓ E) (fun eq => meet (disjoint_iff.mpr eq))
  rintro (_ | i)
  · exact ⟨inf_le_left, d⟩
  exact ⟨inf_le_right, e⟩

/-- Membership in A can be decided without splitting any good event. -/
def ConstantOn (P : Set B) (A : B) : Prop :=
  ∀ D ∈ P, D ≤ A ∨ Disjoint D A

theorem ConstantOn.compl {A D : B} (h : ConstantOn P A) (c : IsCompl A D) : ConstantOn P D :=
  fun E e => (h E e).elim (fun le => .inr (c.disjoint.mono_left le))
    (fun dis => .inl (c.disjoint_left_iff.mp dis))

theorem ConstantOn.inf {A D : B} (h : ConstantOn P A) (k : ConstantOn P D) :
    ConstantOn P (A ⊓ D) := by
  intro F f
  rcases h F f with a | a
  · exact (k F f).imp (le_inf a) (fun d => d.mono_right inf_le_right)
  exact .inr (a.mono_right inf_le_left)

theorem ConstantOn.sup {A D : B} (h : ConstantOn P A) (k : ConstantOn P D) :
    ConstantOn P (A ⊔ D) := by
  intro F f
  rcases h F f with a | a
  · exact .inl (a.trans le_sup_left)
  exact (k F f).imp (fun sub => sub.trans le_sup_right)
    (fun d => disjoint_sup_right.mpr ⟨a, d⟩)

theorem Glues.enlarge {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    (h : Glues P) {D} (d : D ∈ P) : ∃ M, D ≤ M ∧ M ∈ P ∧ ConstantOn P M := by
  by_cases ne : D = ⊥
  · subst D
    exact ⟨⊥, le_rfl, d, fun _ _ => .inr disjoint_bot_right⟩
  obtain ⟨M, ⟨le, good⟩, largest⟩ := greatest_of_σSup faith (fun U => D ≤ U ∧ U ∈ P)
    ⟨D, le_rfl, d⟩ (fun f ok => ⟨(ok 0).1.trans (le_σSup f 0), h D ne f ok⟩)
  refine ⟨M, le, good, fun E e => or_iff_not_imp_right.mpr fun hit => ?_⟩
  exact le_sup_left.trans (largest _ ⟨le.trans le_sup_right, h.merge e good hit⟩)

private theorem first_constant {C : ℕ → Clopen B} (h : ∀ i, ConstantOn P (C i).elt) (i) :
    ConstantOn P (Search.first C i) := by
  apply (h i).inf
  apply ConstantOn.compl _ (Search.seen C i).isCompl'
  induction i with
  | zero => exact fun _ _ => .inr disjoint_bot_right
  | succ i ih => exact (h i).sup ih

theorem coarsest_iff {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    (bool : ComplementedLattice B) (down : IsLowerSet P) :
    (∃ a, Coarsest P a) ↔ Solves P Set.univ ∧ Glues P := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨⟨_, label_cover a, fun i => ⟨trivial, h.1 i⟩⟩, h.glues down⟩
  rintro ⟨⟨W, cov, good⟩, h⟩
  choose M le m const using fun i => h.enlarge faith (good i).2
  choose K comp using fun i => bool.exists_isCompl (M i)
  let C (i) : Clopen B := ⟨M i, K i, comp i⟩
  have full : σSup (fun i => (C i).elt) = ⊤ := top_unique (cov.ge.trans (σSup_le_σSup le))
  let a := Search.firstAnswer C full
  refine ⟨a, fun i => ?_, fun D d => ?_⟩
  · dsimp only [a]
    rw [Search.firstAnswer_eq]
    exact down inf_le_left (m i)
  by_cases e : D = ⊥
  · exact ⟨0, e.le.trans bot_le⟩
  obtain ⟨i, hit⟩ := Certification.hits_cover e (label_cover a)
  dsimp only [a] at hit ⊢
  rw [Search.firstAnswer_eq] at hit
  exact ⟨i, ((first_constant (C := C) const i D d).resolve_right hit).trans
    (Search.firstAnswer_eq C full i).ge⟩

variable {X : Type u} [SigmaFrame X] (b : X →σ B)

theorem ConstantOn.trace {F} (h : ConstantOn P F) : F ∈ traces b P := by
  intro D d
  rcases h D d with le | dis
  · exact ⟨⊤, by rw [b.map_top, top_inf_eq, inf_eq_right.mpr le]⟩
  exact ⟨⊥, by rw [b.map_bot, bot_inf_eq, dis.symm.eq_bot]⟩

/-- Adding the old information preserves leastness among *all* report
families, including those with overlapping reports. -/
theorem Coarsest.forced {a : Set ℕ →σ B} (h : Coarsest P a) :
    traces b P = labelReports b a := by
  have solve : ByLabel b P (labelReports b a) := ⟨a, rfl, h.1⟩
  refine le_antisymm (EventTask.forced solve.decisions.1 solve.solves) ?_
  apply generated_le (trace_family _ _)
  rintro _ ⟨U, rfl⟩
  apply ConstantOn.trace
  intro D d
  obtain ⟨i, le⟩ := h.2 D d
  by_cases mem : i ∈ U
  · exact .inl (le.trans (a.monotone (Set.singleton_subset_iff.mpr mem)))
  have dis : Disjoint ({i} : Set ℕ) U := Set.disjoint_singleton_left.mpr mem
  exact .inr (Disjoint.mono_left le (disjoint_iff.mpr (by rw [← a.map_inf, dis.eq_bot, a.map_bot])))

variable {Q : Type v} {Ans : Q → Type w}

/-- For exact answers, validity regions for distinct answers are disjoint. -/
def Exact (U : ∀ q, Ans q → B) : Prop :=
  ∀ q a a', a ≠ a' → Disjoint (U q a) (U q a')

theorem Exact.glues {U : ∀ q, Ans q → B} (h : Exact U) : Glues (supports U) := by
  intro D ne f ok q
  choose a ha using fun i => (ok i).2 q
  refine ⟨a 0, σSup_le _ _ ?_⟩
  intro i
  have e : a i = a 0 := by
    by_contra diff
    exact ne (bot_unique ((le_inf ((ok i).1.trans (ha i)) ((ok 0).1.trans (ha 0))).trans
      (h q _ _ diff).le_bot))
  exact (ha i).trans (by rw [e])

section Measured
variable {μ : SigmaValuation X} [IsFiniteValuation μ] (fit : IsFitted X)
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

theorem least_of_glues {P : Set H} (down : IsLowerSet P) (g : Glues P)
    (ok : Solves P Set.univ) :
    ByLabel J P (traces J P) ∧ IsLeast {S | Refinement μ fit S ∧ Solves P S} (traces J P) := by
  obtain ⟨a, h⟩ := (coarsest_iff (faithful μ fit) (hull_boolean fit) down).mpr ⟨ok, g⟩
  have label : ByLabel J P (traces J P) := ⟨a, h.forced J, h.1⟩
  exact ⟨label, ⟨label.decisions.refinement fit, label.solves⟩,
    fun {_} t => forced (t.1.family fit) t.2⟩

theorem exact_least {U : ∀ q, Ans q → H} (h : Exact U) (ok : Solves (supports U) Set.univ) :
    ByLabel J (supports U) (traces J (supports U)) ∧
      IsLeast {S | Refinement μ fit S ∧ Solves (supports U) S} (traces J (supports U)) :=
  least_of_glues fit (hereditary U) h.glues ok

end Measured
end
end LocaleLean.Integration.EventTask
