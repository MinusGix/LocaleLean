/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoinProperOpens
import LocaleLean.Integration.BooleanCoin
import LocaleLean.Integration.UltrafilterWeight

/-! # The order density of the fair-coin measure algebra

Any Boolean σ-frame containing random opens needs at least cof(N)
basic opens. The Boolean hull of random opens attains this bound.
The statement concerns order density and permits countable joins.
-/

open Cardinal Order SigmaCompleteLattice PartitionCardinal
open LocaleLean.Integration.Conditioning
noncomputable section

namespace SigmaFrame.IsSigmaBasis
variable {Y : Type*} [SigmaFrame Y] {ι : Type*} {b : ι → Y}

theorem hit (s : IsSigmaBasis b) {x : Y} (n : x ≠ ⊥) :
    ∃ i, b i ≤ x ∧ b i ≠ ⊥ := by
  by_contra! k
  exact n (bot_unique (s.order x ⊥ fun i l => (k i l).le))

theorem of_boolean (p : HasPrincipalIdeals Y) (a : ComplementedLattice Y)
    (h : ∀ x : Y, x ≠ ⊥ → ∃ i, b i ≤ x ∧ b i ≠ ⊥) : IsSigmaBasis b := by
  apply of_principal p
  intro x y l
  obtain ⟨z,k⟩ := a.exists_isCompl y
  apply k.le_left_iff.mpr
  rw [disjoint_iff]
  by_contra n
  obtain ⟨i,u,t⟩ := h _ n
  exact t (bot_unique (k.disjoint (l i (u.trans inf_le_left)) (u.trans inf_le_right)))

end SigmaFrame.IsSigmaBasis

namespace CantorSpace.NullPieces
open NoAlarm
variable {Y : Type*} [SigmaFrame Y] {ι : Type} {b : ι → Y}

/-- Each proper upper bound in the target cuts out a greatest
observable in the source. -/
theorem greatest_below (j : RandomOpens →σ Y) (W : Y) (n : W ≠ ⊤) :
    ∃ v : ProperOpen, ∀ u, u ≤ v.val ↔ j u ≤ W := by
  let J : SigmaIdeal RandomOpens := {
    carrier := {u | j u ≤ W}
    down_closed := fun _ _ e k => (j.monotone e).trans k
    bot_mem := j.map_bot.le.trans bot_le
    σSup_mem := fun g h => (j.map_σSup g).le.trans (σSup_le _ _ h) }
  obtain ⟨v,k,m⟩ := random_basis.principalIdeals J
  refine ⟨⟨v,?_⟩,fun _ => ⟨fun e => (j.monotone e).trans k,fun z => m _ z⟩⟩
  rintro rfl
  exact n (top_unique (j.map_top.ge.trans k))

theorem lower_bound (j : RandomOpens →σ Y) (f : Function.Injective j)
    (a : ComplementedLattice Y) (s : SigmaFrame.IsSigmaBasis b) :
    cof StreamNull ≤ #ι := by
  choose c hc using fun i => a.exists_isCompl (b i)
  let T := {i // b i ≠ ⊥}
  have g (i : T) : c i ≠ ⊤ := by
    intro h
    exact i.property (bot_unique ((hc i).disjoint le_rfl (le_top.trans h.ge)))
  choose v hv using fun i => greatest_below j _ (g i)
  have co : IsCofinal (Set.range v) := by
    intro u
    obtain ⟨z,l⟩ := a.exists_isCompl (j u.val)
    have n : z ≠ ⊥ := by
      intro h
      exact u.property (f (by rw [j.map_top]; simpa [h] using l.sup_eq_top))
    obtain ⟨i,k,m⟩ := s.hit n
    let t : T := ⟨i,m⟩
    exact ⟨_,Set.mem_range_self t,(hv t _).mpr
      ((hc i).le_right_iff.mpr (l.disjoint.mono_right k))⟩
  exact null_cof_le_proper.trans ((Order.cof_le co).trans
    (mk_range_le.trans (mk_subtype_le _)))

end CantorSpace.NullPieces

namespace CantorSpace.BooleanCoin
open NullPieces NoAlarm

theorem small_closed {x : Events} (n : x ≠ ⊥) :
    ∃ (u : ProperOpen) (y : Events), IsCompl (tests u.val) y ∧ y ≤ x := by
  obtain ⟨U,V,g,e⟩ := (hull_covers random_fitted).normal_form strict (complemented _ _) x
  have p : ∃ i, U i ≠ ⊤ := by
    by_contra! k
    exact n (bot_unique (e.ge.trans (σSup_le _ _ fun i => (g i).disjoint
      (le_top.trans (show tests (U i) = ⊤ by rw [k i,tests,SigmaFrameHom.map_top]).ge) le_rfl)))
  obtain ⟨i,m⟩ := p
  exact ⟨⟨U i,m⟩,V i,g i,(le_σSup V i).trans_eq e⟩

theorem weight (κ : Cardinal.{0}) :
    WeightLE κ Events ↔ cof StreamNull ≤ κ := by
  constructor
  · rintro ⟨ι,b,s,l⟩
    exact (NullPieces.lower_bound tests
      (injective_of_faithful _ random_fitted randomValuation_faithful) boolean s).trans l
  intro k
  obtain ⟨S,h,e⟩ := exists_cof_eq ProperOpen
  choose c g using fun v : S => boolean.exists_isCompl (tests v.val.val)
  refine ⟨S,c,SigmaFrame.IsSigmaBasis.of_boolean strict.principalIdeals boolean ?_,
    e.le.trans (proper_cofinality.le.trans k)⟩
  intro x n
  obtain ⟨u,y,q,r⟩ := small_closed n
  obtain ⟨v,m,l⟩ := h u
  let i : S := ⟨v,m⟩
  refine ⟨i,(q.le_right_iff.mpr ((g i).disjoint.symm.mono_right
    (tests.monotone l))).trans r,fun z => ?_⟩
  apply v.property
  apply injective_of_faithful _ random_fitted randomValuation_faithful
  have t : tests v.val ⊔ c i = ⊤ := (g i).sup_eq_top
  rw [z,sup_bot_eq] at t
  exact t.trans tests.map_top.symm

end CantorSpace.BooleanCoin
end
