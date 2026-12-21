/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RelativeContinuity
import LocaleLean.Integration.ClearHitTests
import LocaleLean.Integration.BooleanNulls

/-! # From hitting all regions to a countable cover stable under restriction

For a family of complemented tests it suffices to hit every nonempty
region. Taking a countable subfamily uses Lindelöfness of the dual
congruence order. No basis is used for this step.
-/

open Order SigmaCompleteLattice
namespace Order
variable {M : Type*} [Coframe M] {ι : Type*}

theorem select_hits (small : CountableMeetsAt (⊥ : M)) (p q : ι → M)
    (c : ∀ i, IsCompl (p i) (q i)) (a : ι)
    (h : ∀ x : M, x ≠ ⊥ → ∃ i, ¬ Disjoint x (p i)) :
    ∃ t : ℕ → ι, (⨅ n, q (t n)) = ⊥ ∧ ∀ x, x = ⨆ n, x ⊓ p (t n) := by
  have e : IsGLB (Set.range q) ⊥ := by
    refine ⟨fun _ _ => bot_le,fun x r => ?_⟩
    by_contra l
    obtain ⟨i,k⟩ := h x (fun e => l e.le)
    exact k ((c i).le_right_iff.mp (r (Set.mem_range_self i)))
  obtain ⟨s,l,n,g⟩ := small _ e
  obtain ⟨v,d⟩ := (n.insert (q a)).exists_eq_range (Set.insert_nonempty _ _)
  have b (i) : v i ∈ Set.range q := by
    have r : v i ∈ insert (q a) s := d.symm ▸ Set.mem_range_self i
    exact r.elim (fun m => ⟨a,m.symm⟩) (fun m => l m)
  choose t k using b
  have eq : (⨅ n, q (t n)) = ⊥ := by
    refine bot_unique (g.2 fun x m => ?_)
    obtain ⟨i,rfl⟩ := (show x ∈ Set.range v by rw [← d]; exact Set.mem_insert_of_mem _ m)
    exact (iInf_le (fun n => q (t n)) i).trans_eq (k i)
  exact ⟨t,eq,fun x => (inf_top_eq x).symm.trans
    (local_join_of_complements isCompl_top_bot (fun i => c (t i)) eq.symm x)⟩

end Order

open LocaleLean.Integration Order SigmaValuation
noncomputable section
namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]
local notation "L" => SigmaSublocale X

/-- The least closed region containing a given region, with its hit test. -/
theorem closed_hull_hits (p : SigmaFrame.HasPrincipalIdeals X) (D : L) :
    ∃ w, D ≤ closedSub w ∧ ∀ v, Disjoint D (openSub v) → Disjoint (closedSub w) (openSub v) := by
  obtain ⟨w,m,k⟩ := p (generalizedClosedStar D)
  have h (u) : u ∈ generalizedClosedStar D ↔ D ≤ closedSub u := by
    rw [mem_star,le_closedSub_iff_rel_bot]
  refine ⟨w,(h _).mp m,fun v d => (closedSub_isCompl_openSub _).le_left_iff.mp ?_⟩
  exact closedSub_anti (k v ((h _).mpr ((closedSub_isCompl_openSub _).le_left_iff.mpr d)))

theorem closed_refinement (g : ClopenGenerated X) {v w : X} {D : SigmaSublocale X}
    (l : D ≤ closedSub w) (n : ¬ Disjoint D (openSub v)) :
    ∃ u, closedSub u ≤ openSub v ⊓ closedSub w ∧ ¬ Disjoint D (closedSub u) := by
  obtain ⟨a,rfl⟩ := g v
  obtain ⟨i,k⟩ : ∃ i, ¬ Disjoint D (openSub (a i).elt) := by
    by_contra! t
    apply n
    rw [disjoint_iff,inf_openSub_σSup]
    exact bot_unique (SigmaSublocale.iSup_le _ _ fun i => (t i).eq_bot.le)
  refine ⟨(a i).compl ⊔ w,?_,?_⟩
  · rw [closedSub_sup,← openSub_eq_closedSub (a i).isCompl']
    exact inf_le_inf_right _ (openSub_mono (le_σSup (fun j => (a j).elt) i))
  rw [closedSub_sup,← openSub_eq_closedSub (a i).isCompl']
  exact fun d => k (fun x b e => d b (le_inf e (b.trans l)))

end SigmaSublocale
end
