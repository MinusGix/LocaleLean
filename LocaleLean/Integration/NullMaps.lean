/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoframeLaws
import LocaleLean.Integration.NullReconstruction

/-! # A coframe map is determined by its action on exact nulls

Cheap open covers in the codomain of the underlying map and a countable
basis in the domain suffice. No ambient join-preservation assumption is
made. The key is that every principal clear piece has null direct image.
-/

open SigmaSublocale SigmaCompleteLattice
open scoped ENNReal

namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)

/-- Covers by countably many opens of arbitrarily small individual price. -/
def CheapCovers : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ s : ℕ → X, σSup s = ⊤ ∧ ∀ i, μ (s i) < ε

theorem cheapCovers_of_null_join (principal : SigmaFrame.HasPrincipalIdeals X)
    (cov : SupSet.sSup μ.nullPieces = ⊤) : μ.CheapCovers := by
  intro ε pos
  let S := {u : X | μ u < ε}
  obtain ⟨T,sub,ct,upper⟩ := principal.countable_upperBounds S
  obtain ⟨s,eq⟩ := (ct.insert ⊥).exists_eq_range (Set.insert_nonempty _ _)
  have bound : σSup s ∈ upperBounds S := upper fun u mem => by
    obtain ⟨i,rfl⟩ := (show u ∈ Set.range s from eq ▸ Set.mem_insert_of_mem _ mem)
    exact le_σSup s i
  refine ⟨s,?_,fun i => ?_⟩
  · have le : SupSet.sSup μ.nullPieces ≤ openSub (σSup s) := by
      apply _root_.sSup_le
      intro Z hZ
      obtain ⟨u,h⟩ := iInf_lt_iff.mp ((show μ.outerSub Z = 0 from hZ).trans_lt pos)
      obtain ⟨le,small⟩ := iInf_lt_iff.mp h
      exact le.trans (openSub_mono (bound small))
    rw [cov,← openSub_top (α := X),openSub_le_openSub_iff] at le
    exact top_unique le
  have mem : s i ∈ insert ⊥ T := eq.symm ▸ Set.mem_range_self i
  exact mem.elim (fun z => z.symm ▸ μ.map_bot.trans_lt pos) (fun h => sub h)

/-- An ambient meet formula for an arbitrary null piece. -/
theorem eq_meet_exact (fit : IsFitted X) (p : μ.nullPieces) :
    p.val = ⨅ q : μ.exactPieces, ⨅ _ : p ≤ q.val, q.val.val := by
  refine le_antisymm (_root_.le_iInf fun _ => _root_.le_iInf fun le => le) ?_
  apply fit
  intro u le
  obtain ⟨G,sub,g⟩ := null_gdelta_envelope μ p
  let q : μ.exactPieces := ⟨⟨G.val ⊓ openSub u,μ.nullPieces_lower inf_le_left G.property⟩,
    (gdelta_iff_dual_lindelof fit _).mpr (g.dual_lindelof.sup
      (gdelta_of_complemented fit ⟨_,openSub_isCompl_closedSub u⟩).dual_lindelof)⟩
  exact _root_.iInf_le_of_le q (_root_.iInf_le_of_le
    (show p ≤ q.val from le_inf (show p.val ≤ G.val from sub) le) inf_le_right)

end SigmaValuation

namespace Order.IsCoframeMap
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {F G : SigmaSublocale X → SigmaSublocale Y} (h : IsCoframeMap F)
  {μ : SigmaValuation X} (fit : IsFitted X) (cheap : μ.CheapCovers)
  (basis : SigmaFrame.HasCountableBasis Y)

include fit cheap basis

/-- Each principal clear piece in Y has a null image in X, even when
no law on Y has been chosen. -/
theorem image_clear_null (u : Y) :
    μ.outerSub (h.image (clearCongr (SigmaIdeal.principal u))) = 0 := by
  classical
  by_contra bad
  obtain ⟨δ,pos,lt⟩ := ENNReal.exists_pos_sum_of_countable' bad ℕ
  obtain ⟨b,hb⟩ := basis
  have hit (i : ℕ) : ∃ v, μ v < δ i ∧
      (¬ b i ≤ u → ¬ (F (openSub v)).rel u (u ⊔ b i)) := by
    obtain ⟨s,cover,cost⟩ := cheap _ (pos i)
    by_contra! miss
    have fail : ¬ b i ≤ u := (miss _ (cost 0)).1
    have top : (⨆ j, F (openSub (s j))) = ⊤ := by
      rw [← h.open_join,cover,openSub_top,h.map_top]
    have r : (⨆ j, F (openSub (s j))).rel u (u ⊔ b i) := by
      rintro _ ⟨j,rfl⟩
      exact (miss _ (cost j)).2
    rw [top] at r
    exact fail (sup_eq_left.mp (show u = u ⊔ b i from r).symm)
  choose v cost detect using hit
  have bound := (LocaleLean.Integration.TailLaw.countable_subadditive v μ).trans
    (tsum_le_tsum fun i => (cost i).le)
  apply lt.not_ge
  apply le_trans _ bound
  apply μ.outerSub_le_of_le
  apply (h.adjoint fit _ _).mpr
  apply (clear_principal_le_iff u _).mpr
  intro a rel
  apply hb
  intro i hi
  by_contra no
  apply detect i no
  have le := h.mono (openSub_mono (le_σSup v i))
  have e := (F (openSub (v i))).inf_congr (le _ _ rel)
    ((F (openSub (v i))).refl (u ⊔ b i))
  simpa only [inf_eq_left.mpr (le_sup_left : u ≤ u ⊔ b i),
    inf_eq_right.mpr (sup_le_sup_left hi u)] using e

include h in
/-- The images of the nulls cover even after intersection with
an arbitrary region. A cover of top alone would not imply this. -/
theorem local_cover (Z : SigmaSublocale Y) :
    Z = ⨆ p : μ.nullPieces, Z ⊓ F p.val := by
  refine le_antisymm (le_of_clear_principal_le basis fun u le => ?_)
    (_root_.iSup_le fun _ => inf_le_left)
  exact _root_.le_iSup_of_le ⟨_,h.image_clear_null fit cheap basis u⟩
    (le_inf le ((h.adjoint fit).le_u_l _))

include h in
/-- Inverse image of a region is the join of inverse images of its null
parts. The map need not preserve arbitrary joins. -/
theorem from_null (A : SigmaSublocale X) :
    F A = ⨆ p : μ.nullPieces, ⨆ _ : p.val ≤ A, F p.val := by
  refine le_antisymm ?_ (_root_.iSup_le fun _ => _root_.iSup_le fun le => h.mono le)
  conv_lhs => rw [h.local_cover fit cheap basis (F A)]
  apply _root_.iSup_le
  intro p
  rw [← h.map_inf]
  exact _root_.le_iSup_of_le ⟨A ⊓ p.val,μ.nullPieces_lower inf_le_right p.property⟩
    (_root_.le_iSup_of_le (show A ⊓ p.val ≤ A from inf_le_left) le_rfl)

include h in
/-- Values on the exact null exceptions suffice even without invertibility. -/
theorem ext_exact (k : IsCoframeMap G)
    (eq : ∀ q : μ.exactPieces, F q.val.val = G q.val.val) : F = G := by
  have agree (p : μ.nullPieces) : F p.val = G p.val := by
    rw [μ.eq_meet_exact fit p]
    simp_rw [h.map_iInf,k.map_iInf,eq]
  funext A
  rw [h.from_null fit cheap basis,k.from_null fit cheap basis]
  simp_rw [agree]

end Order.IsCoframeMap

namespace CantorSpace.NullPieces
theorem cheapCovers : randomValuation.CheapCovers :=
  randomValuation.cheapCovers_of_null_join random_basis.principalIdeals all_null_join_top

end CantorSpace.NullPieces
