/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RelativeRarity

/-! # What happens if the covering regions need not be null?

Some member of every countable cover contains a nonempty cut of Y
precisely when Y has positive outer price. For null Y there is even
a countable cover of top by complemented regions all missing Y.
-/

open Order SigmaSublocale LocaleLean.Integration
namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [μ.IsFiniteValuation]
  (i : IsFitted X) (f : Random.IsFaithful μ) {Y : SigmaSublocale X}
local notation "L" => SigmaSublocale X
include i f

theorem disjoint_cover_iff :
    μ.outerSub Y = 0 ↔ ∃ T : ℕ → L, (∀ n, IsComplemented (T n)) ∧
      (∀ n, Disjoint (T n) Y) ∧ (⨆ n, T n) = ⊤ :=
  (Random.null_iff_rare μ i f _).trans
    (ComplementedCCC.rare_iff (basis_regions X)
      (FiniteLaw.complemented_ccc (μ := ⟨μ,inferInstance⟩) f))

theorem positive_iff_cut :
    μ.outerSub Y ≠ 0 ↔ ∀ T : ℕ → L, Y ≤ ⨆ n, T n → ∃ n, ContainsCut (T n) Y := by
  refine ⟨fun z T l => ?_,fun h z => ?_⟩
  · by_contra! bad
    apply z
    apply (Random.null_iff_no_complemented μ i f Y).mpr
    intro C a c
    have p (n) : μ.outerSub (T n ⊓ C) = 0 := by
      apply (Random.null_iff_no_complemented μ i f _).mpr
      intro D b d
      have k : Y ⊓ D = D := inf_eq_right.mpr (b.trans (inf_le_right.trans a))
      by_contra w
      exact bad n ⟨D,d,k.le.trans (b.trans inf_le_left),fun y => w (k.symm.trans y)⟩
    obtain ⟨E,e⟩ := c
    have r : C ≤ ⨆ n, T n ⊓ C := by
      refine (inf_idem C).ge.trans ?_
      apply e.le_sup_right_iff_inf_left_le.mp
      apply (a.trans l).trans
      apply _root_.iSup_le
      intro n
      exact e.le_sup_right_iff_inf_left_le.mpr (_root_.le_iSup (fun j => T j ⊓ C) n)
    have u : (⨆ n, T n ⊓ C) ∈ μ.nullPieces :=
      μ.nullPieces_closed _ (by rintro _ ⟨n,rfl⟩; exact p n) (Set.countable_range _)
    exact (Random.null_iff_no_complemented μ i f C).mp
      (μ.nullPieces_lower r u) _ le_rfl ⟨_,e⟩
  obtain ⟨T,_,u,d⟩ := (disjoint_cover_iff i f).mp z
  obtain ⟨n,C,_,a,k⟩ := h T (d.symm ▸ le_top)
  exact k (bot_unique ((u n) a inf_le_left))

end SigmaValuation
