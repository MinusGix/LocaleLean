/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullSplit
import LocaleLean.SigmaSublocale.IdealLattice

/-! # An obstruction to realizing the completion as any sublocale lattice

If the pieces inside null opens have local null envelopes, Lindelöfness
in the dual order of the completion forces a greatest null open.
-/

namespace Order
variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

theorem CountableMeetsAt.map_bot (e : L ≃o M) (h : CountableMeetsAt (⊥ : L)) :
    CountableMeetsAt (⊥ : M) := by
  intro S glb
  have pre : IsGLB (e.symm '' S) ⊥ := by
    rw [← e.symm.map_bot]
    exact e.symm.isGLB_image'.mpr glb
  obtain ⟨T, sub, ct, t⟩ := h _ pre
  refine ⟨e '' T, ?_, ct.image e, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := sub hx
    rwa [e.apply_symm_apply]
  rw [← e.map_bot]
  exact e.isGLB_image'.mpr t

end Order

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

/-- The congruence frame is Lindelöf. In sublocale order this is countable
reduction of every meet equal to bottom. -/
theorem countableMeets_bot : Order.CountableMeetsAt (⊥ : SigmaSublocale X) := by
  intro S glb
  have le : InfSet.sInf S ≤ ⊥ := glb.2 (isGLB_sInf S).1
  obtain ⟨T, sub, ct, cov⟩ :=
    isLindelof_sigmaSublocale_dual (show Set (SigmaSublocale X)ᵒᵈ from S) le
  let R : Set (SigmaSublocale X) := T
  exact ⟨R, sub, ct, fun _ _ => bot_le, fun _ h =>
    (_root_.le_sInf h).trans (show InfSet.sInf R ≤ ⊥ from cov)⟩

end SigmaSublocale

namespace SigmaValuation
open Order BoundedJoinIdeal SigmaSublocale SigmaCompleteLattice
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)

/-- The ideal of null tests has a greatest member. -/
def HasGreatestNullOpen : Prop := ∃ U, μ U = 0 ∧ ∀ V, μ V = 0 → V ≤ U

/-- A countable collection of null opens has a null open upper bound. -/
theorem countable_null_bound (S : Set X) (ct : S.Countable) (z : ∀ U ∈ S, μ U = 0) :
    ∃ U, μ U = 0 ∧ U ∈ upperBounds S := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · exact ⟨⊥, μ.map_bot, by simp⟩
  obtain ⟨f, rfl⟩ := ct.exists_eq_range ne
  refine ⟨σSup f, ?_, by rintro _ ⟨i,rfl⟩; exact le_σSup _ i⟩
  rw [← μ.outerSub_openSub, openSub_σSup]
  exact outerSub_iSup_null fun i =>
    (μ.outerSub_openSub _).trans (z _ (Set.mem_range_self i))

/-- Intersect the ideal with the traces of all complements of null opens.
The meet is empty. A countable subfamily suffices only if there is one
null open dominating every null open. -/
theorem greatestNullOpen_of_countableMeets (env : μ.LocalNullEnvelope)
    (red : CountableMeetsAt (⊥ : BoundedJoinIdeal μ.nullPieces)) :
    μ.HasGreatestNullOpen := by
  let I := μ.nullOpenIdeal env
  let f (u : X) := trace μ.nullPieces_lower (closedSub u)
  let S := insert I (f '' {u | μ u = 0})
  have glb : IsGLB S ⊥ := by
    refine ⟨fun _ _ => bot_le, fun K h p hp => ?_⟩
    obtain ⟨U, z, le⟩ := (show p.val ∈ μ.inNullOpen from h (Set.mem_insert _ _) hp)
    have sub : p.val ≤ closedSub U :=
      h (Set.mem_insert_of_mem I (Set.mem_image_of_mem f z)) hp
    have eq := (le_inf le sub).trans (openSub_inf_closedSub_eq_bot U).le
    exact (mem_bot_iff _).mpr fun q => eq.trans bot_le
  obtain ⟨T, sub, ct, bot⟩ := red S glb
  let A := T ∩ (f '' {u | μ u = 0})
  have choice (x : A) : ∃ u, μ u = 0 ∧ f u = x.val := x.property.2
  choose g z eq using choice
  have : Countable A := (ct.mono Set.inter_subset_left).to_subtype
  obtain ⟨U, zu, ub⟩ := μ.countable_null_bound (Set.range g) (Set.countable_range _)
    (by rintro _ ⟨i, rfl⟩; exact z i)
  refine ⟨U, zu, fun V zv => openSub_le_openSub_iff.mp ?_⟩
  let p : μ.nullPieces := ⟨openSub V ⊓ closedSub U,
    μ.nullPieces_lower inf_le_left ((μ.outerSub_openSub V).trans zv)⟩
  have h : principal p ≤ ⊥ := by
    refine bot.2 fun J hj => principal_le_iff.mpr ?_
    rcases Set.mem_insert_iff.mp (sub hj) with rfl | mem
    · exact (show p.val ∈ μ.inNullOpen from ⟨V, zv, inf_le_left⟩)
    let i : A := ⟨J, hj, mem⟩
    rw [← show f (g i) = J from eq i]
    exact (show p.val ≤ closedSub (g i) from
      inf_le_right.trans (closedSub_anti (ub (Set.mem_range_self i))))
  have kill := (mem_bot_iff _).mp (principal_le_iff.mp h) ⟨⊥, μ.outerSub_bot⟩
  exact (openSub_isCompl_closedSub U).le_left_iff.mpr
    (disjoint_iff.mpr (bot_unique kill))

/-- The ambient σ-frame can even have a different type and universe. -/
theorem greatestNullOpen_of_iso (env : μ.LocalNullEnvelope)
    {Y : Type*} [SigmaFrame Y] (e : SigmaSublocale Y ≃o BoundedJoinIdeal μ.nullPieces) :
    μ.HasGreatestNullOpen :=
  μ.greatestNullOpen_of_countableMeets env (countableMeets_bot.map_bot e)

theorem no_greatest_of_cover (cover : SupSet.sSup μ.inNullOpen = ⊤) (pos : μ ⊤ ≠ 0) :
    ¬ μ.HasGreatestNullOpen := by
  rintro ⟨U, z, greatest⟩
  have top : (⊤ : SigmaSublocale X) ≤ openSub U := by
    rw [← cover]
    exact _root_.sSup_le (by rintro _ ⟨V, h, le⟩; exact le.trans (openSub_mono (greatest V h)))
  have eq : U = ⊤ := top_unique (openSub_le_openSub_iff.mp (by rwa [openSub_top]))
  exact pos (eq ▸ z)

variable [IsFiniteValuation μ] (fit : IsFitted X)
include fit

/-- The complement of the random sublocale, if present, is null. -/
theorem null_of_compl_ran {B : SigmaSublocale X} (c : IsCompl (Random.ran μ) B) :
    μ.outerSub B = 0 := by
  rw [← Random.outerSub_ran_inf μ fit, c.inf_eq_bot, μ.outerSub_bot]

theorem greatestNullOpen_of_complemented (env : μ.LocalNullEnvelope)
    (comp : IsComplemented (Random.ran μ)) : μ.HasGreatestNullOpen := by
  obtain ⟨B, c⟩ := comp
  obtain ⟨U, z, sub⟩ := env B (μ.null_of_compl_ran fit c)
  refine ⟨U, z, fun V hv => openSub_le_openSub_iff.mp (sub _ ?_ ⟨V,hv,le_rfl⟩)⟩
  exact c.le_right_iff.mpr (μ.inNullOpen_disjoint fit ⟨V,hv,le_rfl⟩)

theorem ran_closed_of_greatestNullOpen
    (full : ∀ U, μ U = μ ⊤ → ∃ V, μ V = 0 ∧ IsCompl U V)
    (greatest : μ.HasGreatestNullOpen) :
    ∃ U : X, Random.ran μ = closedSub U := by
  obtain ⟨U, z, ub⟩ := greatest
  refine ⟨U, le_antisymm ?_ (μ.le_ran_of_disjoint_null_opens fit full ?_)⟩
  · exact (openSub_isCompl_closedSub U).le_right_iff.mpr
      (μ.inNullOpen_disjoint fit ⟨U,z,le_rfl⟩).symm
  intro V hv
  exact (closedSub_isCompl_openSub U).disjoint.mono_right (openSub_mono (ub V hv))

end SigmaValuation
