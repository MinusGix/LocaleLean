/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ClosedMargins

/-! # Closed pieces exhausting the exterior of a countable intersection -/

open scoped ENNReal
open SigmaSublocale SigmaValuation SigmaValuation.FiniteLaw SigmaCompleteLattice
open LocaleLean.Integration LocaleLean.Integration.ClopenCuts
noncomputable section
namespace LocaleLean.Integration.NullMatching
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : FiniteLaw X} {ν : FiniteLaw Y}
  {A B F G T : SigmaSublocale X} {a b c d : Clopen X}
local notation "L" => SigmaSublocale X

/-- A family of closed pieces off a sublocale. Their common avoidance
characterizes it. Each overlap is cut out by a clopen test. -/
structure Layers (T : L) where
  part : ℕ → SigmaSublocale X
  closed : ∀ i, Closed (part i)
  away : ∀ i, Disjoint (part i) T
  trace : ∀ i j, ∃ c : Clopen X, part i ⊓ part j = mask c ⊓ part j
  cover : ∀ A : SigmaSublocale X, (∀ i, Disjoint A (part i)) → A ≤ T

/-- Group the closed tests by the first failure, then cover the open
prefix of each group by clopens. No infinite distributivity is used. -/
theorem layers (g : ClopenGenerated X) (h : T.IsGDelta) : Nonempty (Layers T) := by
  obtain ⟨W,e⟩ := h
  let U : ℕ → X := Nat.rec ⊤ fun n u => u ⊓ W n
  have anti : Antitone U := antitone_nat_of_succ_le fun _ => inf_le_left
  choose c hc using fun n => g (U n)
  let R n i := closedSub (W n) ⊓ mask (c n i)
  have sep (n m i j) (l : n < m) : Disjoint (R n i) (R m j) := by
    have v : (c m j).elt ≤ U m := (le_σSup (fun k => (c m k).elt) j).trans (hc m).le
    have w : U m ≤ W n := (anti (show n+1 ≤ m from l)).trans inf_le_right
    exact (closedSub_isCompl_openSub (W n)).disjoint.mono inf_le_left
      (inf_le_right.trans (openSub_mono (v.trans w)))
  refine ⟨⟨fun i => R i.unpair.1 i.unpair.2,
    fun i => Closed.inf ⟨_,rfl⟩ (mask_closed _),?_,?_,?_⟩⟩
  · intro i
    rw [e]
    exact (closedSub_isCompl_openSub (W i.unpair.1)).disjoint.mono inf_le_left
      (SigmaSublocale.iInf_le _ i.unpair.1)
  · suffices ∀ n m i j, ∃ b : Clopen X, R n i ⊓ R m j = mask b ⊓ R m j from
      fun _ _ => this _ _ _ _
    intro n m i j
    rcases lt_trichotomy n m with l | rfl | l
    · exact ⟨⊥,by rw [(sep _ _ _ _ l).eq_bot,mask_bot,bot_inf_eq]⟩
    · exact ⟨c n i,by unfold R; ac_rfl⟩
    exact ⟨⊥,by rw [(sep _ _ _ _ l).symm.eq_bot,mask_bot,bot_inf_eq]⟩
  intro A d
  have all (n : ℕ) : A ≤ openSub (U n) := by
    induction n with
    | zero => change A ≤ openSub (⊤ : X); rw [openSub_top]; exact le_top
    | succ n ih =>
      change A ≤ openSub (U n ⊓ W n)
      rw [openSub_inf]
      refine le_inf ih ((openSub_isCompl_closedSub _).le_left_iff.mpr ?_)
      have t : A ⊓ closedSub (W n) ≤ closedSub (U n) := by
        rw [← hc n]
        apply le_closedSub_σSup
        intro i
        apply (closedSub_isCompl_openSub _).le_left_iff.mpr
        rw [disjoint_iff,inf_assoc]
        have v := d (Nat.pair n i)
        rw [Nat.unpair_pair] at v
        exact v.eq_bot
      exact disjoint_iff.mpr (bot_unique ((closedSub_isCompl_openSub _).disjoint t
        (inf_le_left.trans ih)))
  rw [e]
  exact SigmaSublocale.le_iInf _ _ fun n =>
    (all (n+1)).trans (openSub_mono inf_le_right)

namespace Layers
variable {D : Layers T}

/-- A closed piece which leaves a closed remainder on every layer. -/
structure Eligible (D : Layers T) (F : L) : Prop where
  closed : Closed F
  away : Disjoint F T
  trace : ∀ i, ∃ c : Clopen X, F ⊓ D.part i = mask c ⊓ D.part i

theorem eligible (D : Layers T) (i : ℕ) : D.Eligible (D.part i) :=
  ⟨D.closed i,D.away i,D.trace i⟩

theorem Eligible.bot : D.Eligible ⊥ :=
  ⟨Closed.bot,disjoint_bot_left,fun _ => ⟨⊥,by rw [mask_bot]⟩⟩

theorem Eligible.sup (p : D.Eligible F) (q : D.Eligible G) : D.Eligible (F ⊔ G) := by
  refine ⟨p.closed.sup q.closed,disjoint_sup_left.mpr ⟨p.away,q.away⟩,fun i => ?_⟩
  obtain ⟨c,h⟩ := p.trace i
  obtain ⟨b,k⟩ := q.trace i
  exact ⟨c ⊔ b,by rw [mask_sup,inf_sup_right,inf_sup_right,h,k]⟩

theorem Eligible.cut (p : D.Eligible F) (a : Clopen X) : D.Eligible (F ⊓ mask a) := by
  refine ⟨p.closed.inf (mask_closed a),p.away.mono_left inf_le_left,fun i => ?_⟩
  obtain ⟨c,h⟩ := p.trace i
  exact ⟨a ⊓ c,by rw [inf_comm F,inf_assoc,h,mask_inf,inf_assoc]⟩

theorem Eligible.remaining (p : D.Eligible F) (i : ℕ) :
    ∃ G, D.Eligible G ∧ Disjoint G F ∧ D.part i ≤ G ⊔ F := by
  obtain ⟨a,h⟩ := p.trace i
  refine ⟨_,(D.eligible i).cut aᶜ,?_,?_⟩
  · rw [disjoint_iff,inf_comm _ F,← inf_assoc,h,inf_right_comm,(mask_comp a).inf_eq_bot,
      bot_inf_eq]
  calc
    D.part i = (D.part i ⊓ mask aᶜ) ⊔ (mask a ⊓ D.part i) := by
      rw [sup_comm,inf_comm (mask a),pieces]
    _ ≤ _ := sup_le_sup_left (h.ge.trans inf_le_left) _

end Layers

end LocaleLean.Integration.NullMatching
end
