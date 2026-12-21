/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SimpleExtension

/-! # Resolvable events

Adjoining a positive report A alone gives a fitted observer exactly
when every nonempty event has a nonempty relatively old-open part on
which A is decided. This is the event-algebra version of resolvability
in the sense of Hausdorff. It is symmetric in A and its complement.
-/

namespace LocaleLean.Integration.SimpleExtension
open SigmaValuation SigmaCompleteLattice TailLaw ReportFamily Conditioning
open SigmaSublocale (IsFitted)
noncomputable section
universe u v
variable {X : Type u} {B : Type v} [SigmaFrame X] [SigmaFrame B]
  (b : X →σ B) (A : B)

def Pure (A F : B) : Prop := F ≤ A ∨ Disjoint F A

def Resolvable : Prop :=
  ∀ E : B, E ≠ ⊥ → ∃ V : X, b V ⊓ E ≠ ⊥ ∧ Pure A (b V ⊓ E)

variable {b A} {D : B}

theorem Pure.mono {F : B} (p : Pure A D) (le : F ≤ D) : Pure A F :=
  p.imp (le.trans ·) (fun d => d.mono_left le)

theorem Resolvable.old (b : X →σ B) (U) : Resolvable b (b U) := by
  intro E ne
  by_cases dis : Disjoint E (b U)
  · exact ⟨⊤, by rw [b.map_top, top_inf_eq]; exact ne, .inr (dis.mono_left inf_le_right)⟩
  exact ⟨U, fun eq => dis (disjoint_iff.mpr eq).symm, .inl inf_le_left⟩

theorem Resolvable.compl (h : Resolvable b A) (c : IsCompl A D) : Resolvable b D := by
  intro E ne
  obtain ⟨V, v, p⟩ := h E ne
  exact ⟨V, v, p.elim (fun a => Or.inr (c.disjoint.mono_left a))
    (fun d => Or.inl (c.disjoint_left_iff.mp d))⟩

theorem Resolvable.inf (h : Resolvable b A) (k : Resolvable b D) :
    Resolvable b (A ⊓ D) := by
  intro E ne
  obtain ⟨V, v, yes | no⟩ := h E ne
  · obtain ⟨U, u, p⟩ := k _ v
    refine ⟨U ⊓ V, by rw [b.map_inf, inf_assoc]; exact u, ?_⟩
    rw [b.map_inf, inf_assoc]
    exact p.elim (fun d => Or.inl (le_inf (inf_le_right.trans yes) d))
      (fun dis => Or.inr (dis.mono_right inf_le_right))
  exact ⟨V, v, .inr (no.mono_right inf_le_left)⟩

theorem Resolvable.sup (h : Resolvable b A) (k : Resolvable b D) :
    Resolvable b (A ⊔ D) := by
  intro E ne
  obtain ⟨V, v, yes | no⟩ := h E ne
  · exact ⟨V, v, .inl (yes.trans le_sup_left)⟩
  obtain ⟨U, u, p⟩ := k _ v
  refine ⟨U ⊓ V, by rw [b.map_inf, inf_assoc]; exact u, ?_⟩
  rw [b.map_inf, inf_assoc]
  exact p.elim (fun d => Or.inl (d.trans le_sup_right))
    (fun dis => Or.inr (disjoint_sup_right.mpr ⟨no.mono_left inf_le_right, dis⟩))

section Same
variable {Y : Type u} [SigmaFrame Y] {j : X →σ Y} {F : Y}

/-- If separation holds, restrict the two witnesses to old tests on
the inside and outside of F. Their intersection points to a negative
answer, and if empty on E the first one gives a positive answer. -/
theorem resolvable_of_separates (bool : ComplementedLattice Y)
    (sep : SeparatesAt (reports j F) F) : Resolvable j F := by
  intro E ne
  by_cases off : Disjoint E F
  · exact ⟨⊤, by rw [j.map_top, top_inf_eq]; exact ne, .inr (off.mono_left inf_le_right)⟩
  obtain ⟨Z, z⟩ := bool.exists_isCompl E
  obtain ⟨C, D, c, d, full, out, cut⟩ := sep Z (fun le => off (z.disjoint_left_iff.mpr le).symm)
  obtain ⟨V, v⟩ := inside j F d
  obtain ⟨K, k, l⟩ := outside j F c
  have top : F ⊔ j K = ⊤ := by
    apply top_unique
    rw [← full]
    exact sup_le le_sup_left (l.trans (sup_comm _ _).le)
  have hit : j V ⊓ E ≠ ⊥ := by
    intro e
    apply out
    have part : D ⊓ F ≤ Z := by
      rw [v]
      exact inf_le_left.trans (z.disjoint_left_iff.mp (disjoint_iff.mpr e))
    rw [← inf_top_eq D, ← full, inf_sup_left]
    exact sup_le part cut
  by_cases no : j V ⊓ E ⊓ j K = ⊥
  · exact ⟨V, hit, .inl ((disjoint_iff.mpr no).le_of_codisjoint
      (codisjoint_iff.mpr top).symm)⟩
  refine ⟨V ⊓ K, by rw [j.map_inf, inf_right_comm]; exact no, .inr ?_⟩
  rw [j.map_inf]
  apply disjoint_iff.mpr
  rw [inf_right_comm _ E F, inf_right_comm (j V) (j K) F, ← v]
  exact (z.disjoint_left_iff.mpr ((inf_le_inf inf_le_left k).trans cut)).eq_bot

end Same

section Measured
variable {μ : SigmaValuation X} [IsFiniteValuation μ] (fit : IsFitted X)
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

/-- Apply resolvability to the old closure of the positive event
remaining outside Z. Every relatively nonempty open there meets that
event, hence must have the positive answer. -/
theorem separates_of_resolvable {F : H} (h : Resolvable J F) :
    SeparatesAt (reports J F) F := by
  intro Z bad
  obtain ⟨K, comp⟩ := (hull_boolean fit).exists_isCompl F
  let N := Z ⊔ K
  obtain ⟨I, fixed⟩ := family_interior fit ((original fit μ).family fit)
  obtain ⟨G, g⟩ := (hull_boolean fit).exists_isCompl (I.box N)
  have ne : G ≠ ⊥ := by
    intro e
    have all := g.sup_eq_top
    rw [e, sup_bot_eq] at all
    have t : ⊤ ⊓ F ≤ Z :=
      comp.inf_left_le_of_le_sup_right (all.ge.trans (I.le N))
    exact bad (by simpa using t)
  obtain ⟨V, hit, p⟩ := h G ne
  have out : ¬ J V ≤ N := by
    intro le
    have sub := I.greatest ((fixed _).mpr ⟨V, rfl⟩) le
    exact hit (g.le_left_iff.mp sub).eq_bot
  have yes : J V ⊓ G ≤ F := by
    rcases p with a | d
    · exact a
    apply False.elim
    apply out
    have le := g.symm.le_sup_right_iff_inf_left_le.mpr
      (comp.disjoint_left_iff.mp d)
    exact le.trans (sup_le le_sup_right (I.le N))
  have old := (original fit μ).separatesAt fit (A := J V) ⟨V, rfl⟩
  obtain ⟨C, D, c, d, full, escape, cut⟩ := old N out
  have s := family J F
  have inc : Set.range J ⊆ reports J F := by
    rintro _ ⟨U, rfl⟩
    exact s.old U
  refine ⟨I.box N ⊔ C, D ⊓ F, s.sup (inc ((fixed _).mp (I.idem N))) (inc c),
    s.inf (inc d) (self J F), ?_, fun le => escape (comp.le_sup_right_iff_inf_left_le.mpr le), ?_⟩
  · rw [← sup_assoc]
    exact top_unique (full.ge.trans (sup_le_sup_right
      (g.symm.le_sup_right_iff_inf_left_le.mpr yes) _))
  rw [inf_sup_left, inf_right_comm, inf_right_comm D F C]
  exact sup_le (comp.inf_left_le_of_le_sup_right (inf_le_right.trans (I.le N)))
    (comp.inf_left_le_of_le_sup_right cut)

theorem fitted_iff (F : H) : Refinement μ fit (reports J F) ↔ Resolvable J F := by
  refine ⟨fun r => resolvable_of_separates (hull_boolean fit)
    (r.separatesAt fit (self J F)), fun h => ?_⟩
  apply generated_refinement fit
  rintro _ (rfl : _ = F)
  exact separates_of_resolvable fit h

theorem fitted_iff_complement {F D : H} (c : IsCompl F D) :
    Refinement μ fit (reports J F) ↔ Refinement μ fit (reports J D) := by
  rw [fitted_iff, fitted_iff]
  exact ⟨fun h => h.compl c, fun h => h.compl c.symm⟩

end Measured
end
end LocaleLean.Integration.SimpleExtension
