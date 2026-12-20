/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PrescribedClopens

/-! # Strict price gaps in cells meeting a dense sublocale -/

open scoped ENNReal
open SigmaSublocale SigmaValuation SigmaValuation.FiniteLaw SigmaCompleteLattice
open LocaleLean.Integration LocaleLean.Integration.ClopenCuts
noncomputable section
namespace LocaleLean.Integration.NullMatching
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : FiniteLaw X} {ν : FiniteLaw Y}
  {A B F G T : SigmaSublocale X} {a b c d : Clopen X}
local notation "L" => SigmaSublocale X

theorem pieces (A : L) (c : Clopen X) :
    A ⊓ mask c ⊔ A ⊓ mask cᶜ = A := by
  rw [← inf_sup_left,(mask_comp c).sup_eq_top,inf_top_eq]

theorem prices (μ : FiniteLaw X) (A : L) (c : Clopen X) :
    amount μ (A ⊓ mask c) + amount μ (A ⊓ mask cᶜ) = amount μ A := by
  rw [← amount_sum μ ((mask_comp c).disjoint.mono inf_le_right inf_le_right),pieces]

namespace Splittable
variable (s : Splittable μ)
include s

theorem zero_of_amount (h : IsComplemented F) (z : amount μ F = 0) : F = ⊥ := by
  apply (Random.faithful_iff_complemented _ s.fit).mp s.faith _ h
  rw [← s.ordinary]
  exact ((ENNReal.toReal_eq_zero_iff _).mp z).resolve_right (μ.price_ne_top _)

theorem strict (h : IsComplemented F) (k : IsComplemented G) (e : F < G) :
    amount μ F < amount μ G := by
  obtain ⟨K,c⟩ := h
  have l : F ⊔ (G ⊓ K) = G := by rw [sup_inf_left,sup_eq_right.mpr e.le,c.sup_eq_top,inf_top_eq]
  have w := amount_sum μ (c.disjoint.mono_right (inf_le_right : G ⊓ K ≤ K))
  rw [l] at w
  refine (amount_mono μ e.le).lt_of_ne fun m => e.ne ?_
  have v := s.zero_of_amount (k.inf ⟨_,c.symm⟩) (show amount μ (G ⊓ K) = 0 by linarith)
  rwa [v,sup_bot_eq] at l

theorem margin (d : IsDense T) (p : Closed F) (q : Disjoint F T) (ha : a ≠ ⊥) :
    amount μ (F ⊓ mask a) < cost μ.val a := by
  rw [← amount_mask]
  refine s.strict (p.comp.inf (mask_closed a).comp) (mask_closed a).comp
    (lt_of_le_of_ne inf_le_right fun e => ha ?_)
  have t := (closedSub_isCompl_openSub a.elt).le_left_iff.mpr
    (q.symm.mono_right (inf_eq_right.mp e))
  exact Clopen.ext (d _ (T.symm ((le_closedSub_iff_rel_bot _ _).mp t)))

theorem space (p : Closed F) {r : ℝ} (l : amount μ (F ⊓ mask b) < cost μ.val b - r) :
    ∃ c ≤ b, Disjoint (mask c) F ∧ r < cost μ.val c := by
  obtain ⟨a,h,u,v⟩ := s.tube (p.inf (mask_closed b)) inf_le_right l
  have t := ClopenCuts.split μ.val b a
  rw [inf_eq_right.mpr h] at t
  refine ⟨b ⊓ aᶜ,inf_le_left,Disjoint.symm ?_,by linarith⟩
  rw [disjoint_iff,mask_inf,← inf_assoc]
  exact ((mask_comp a).disjoint.mono_left u).eq_bot

end Splittable

end LocaleLean.Integration.NullMatching
end
