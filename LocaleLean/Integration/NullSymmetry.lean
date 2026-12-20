/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullObservables
import LocaleLean.Integration.RandomProducts

/-! # Symmetries of the measured sublocale lattice that move opens

Toggle a chosen set of bits only on an invariant closed part with empty
interior. The split uses complementary sublocales. The resulting involution
preserves every outer mass. Exactly the toggled coordinate tests leave the
family of observable opens.
-/

namespace CantorSpace.NullPieces
open MeasureTheory TopologicalSpace SigmaSublocale NoAlarm
noncomputable section

local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X

/-- The observable that bit i is heads. -/
def bit (i : ℕ) : X := randomMap (cylinder {i} (fun _ => true)).elt

namespace Toggle
variable (m : Set ℕ)

open Classical in
private def twist (i : ℕ) : Bool → Bool := if i ∈ m then Bool.not else id

def bits : ContinuousMap (ℕ → Bool) (ℕ → Bool) :=
  ⟨fun x i => twist m i (x i), continuous_pi fun i =>
    (continuous_of_discreteTopology (f := twist m i)).comp (continuous_apply i)⟩

private def onOpens : Opens (ℕ → Bool) →σ Opens (ℕ → Bool) :=
  SigmaFrameHom.ofFrameHom (Opens.comap (bits m))

open Classical in
theorem bits_apply (x : ℕ → Bool) (i : ℕ) :
    bits m x i = if i ∈ m then !(x i) else x i := by
  change twist m i (x i) = _
  unfold twist
  split <;> rfl

theorem bits_measure : cantorMeasure.map (bits m) = cantorMeasure := by
  have one : fairCoin.map Bool.not = fairCoin := by
    apply Measure.ext_of_singleton
    intro b
    have e : Bool.not ⁻¹' {b} = {(!b)} := by ext c; cases b <;> cases c <;> simp
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), e,
      fairCoin_singleton, fairCoin_singleton]
  have each (i : ℕ) : fairCoin.map (twist m i) = fairCoin := by
    unfold twist
    split
    · exact one
    exact Measure.map_id
  simpa only [each] using! Measure.infinitePi_map_pi (fun _ : ℕ => fairCoin)
    (Y := fun _ => Bool) (f := twist m) (fun _ => measurable_of_countable _)

private theorem onOpens_mass (U : Opens (ℕ → Bool)) :
    cantorValuation (onOpens m U) = cantorValuation U := by
  change cantorMeasure (bits m ⁻¹' (U : Set (ℕ → Bool))) = cantorMeasure _
  rw [← Measure.map_apply (bits m).continuous.measurable U.isOpen.measurableSet, bits_measure]

/-- Toggle just the bits in m on the random quotient. -/
def flip : X →σ X :=
  Random.mapReports opens_isFitted opens_isFitted (onOpens m) (onOpens_mass m)

theorem flip_twice (U : X) : flip m (flip m U) = U := by
  induction U using SigmaSublocale.Quotient.inductionOn
  rename_i A
  change randomMap (onOpens m (onOpens m A)) = randomMap A
  apply congrArg randomMap
  ext x
  change bits m (bits m x) ∈ A ↔ x ∈ A
  have inv : bits m (bits m x) = x := by
    funext i
    change twist m i (twist m i (x i)) = _
    unfold twist
    split <;> simp
  rw [inv]

theorem flip_mass (U : X) : randomValuation (flip m U) = randomValuation U :=
  Random.mapReports_mass opens_isFitted opens_isFitted (onOpens m) (onOpens_mass m) U

theorem fixed_prefix {n : ℕ} (w : Fin n → Bool) (fix : ∀ i < n, i ∉ m) :
    flip m (randomMap (prefixCylinder w).elt) = randomMap (prefixCylinder w).elt := by
  change randomMap (onOpens m _) = _
  apply congrArg randomMap
  ext x
  change bits m x ∈ (prefixCylinder w).elt ↔ x ∈ (prefixCylinder w).elt
  rw [mem_prefix, mem_prefix]
  exact forall_congr' fun i => by
    change twist m i (x i) = w i ↔ _
    simp [twist, fix _ i.isLt]

theorem fixed_bit (i : ℕ) (hi : i ∉ m) : flip m (bit i) = bit i := by
  change randomMap (onOpens m (cylinder {i} (fun _ => true)).elt) = randomMap _
  apply congrArg randomMap
  ext x
  change bits m x ∈ (cylinder {i} (fun _ => true)).elt ↔ _
  simp only [mem_cylinder, Finset.mem_singleton, forall_eq]
  change twist m i (x i) = _ ↔ _
  simp [twist, hi]

theorem bit_split (i : ℕ) (hi : i ∈ m) : IsCompl (bit i) (flip m (bit i)) := by
  let A := (cylinder {i} (fun _ => true)).elt
  have test (x : ℕ → Bool) : x ∈ A ↔ x i = true := by simp [A]
  have turn (x : ℕ → Bool) : bits m x i = !(x i) := by
    change twist m i (x i) = _
    simp [twist, hi]
  change IsCompl (randomMap A) (randomMap (onOpens m A))
  constructor
  · apply disjoint_iff.mpr
    rw [← randomMap.map_inf, ← randomMap.map_bot]
    apply congrArg randomMap
    ext x
    change x ∈ A ∧ bits m x ∈ A ↔ False
    rw [test, test, turn]
    cases x i <;> simp
  · apply codisjoint_iff.mpr
    rw [← randomMap.map_sup, ← randomMap.map_top]
    apply congrArg randomMap
    ext x
    change x ∈ A ∨ bits m x ∈ A ↔ True
    rw [test, test, turn]
    cases x i <;> simp

private def act (Z : L) : L :=
  kernel ((SigmaSublocale.Quotient.mkHom Z).comp (flip m))

private theorem act_rel (Z : L) (a b : X) :
    (act m Z).rel a b ↔ Z.rel (flip m a) (flip m b) := SigmaSublocale.Quotient.mk_eq_mk

private theorem act_twice (Z : L) : act m (act m Z) = Z := by
  ext a b
  rw [act_rel, act_rel, flip_twice, flip_twice]

private theorem act_mono : Monotone (act m) :=
  fun _ _ h _ _ e => (act_rel _ _ _ _).mpr (h _ _ ((act_rel _ _ _ _).mp e))

def action : L ≃o L where
  toFun := act m
  invFun := act m
  left_inv := act_twice m
  right_inv := act_twice m
  map_rel_iff' := by
    intro A B
    change act m A ≤ act m B ↔ A ≤ B
    exact ⟨fun h => by simpa only [act_twice] using act_mono m h, fun h => act_mono m h⟩

theorem action_open (U : X) : action m (openSub U) = openSub (flip m U) := by
  change act m _ = _
  ext a b
  rw [act_rel]
  change flip m a ⊓ U = flip m b ⊓ U ↔ a ⊓ flip m U = b ⊓ flip m U
  have inj : Function.Injective (flip m) := Function.Involutive.injective (flip_twice m)
  rw [← inj.eq_iff (a := a ⊓ flip m U), (flip m).map_inf, (flip m).map_inf, flip_twice]

theorem action_mass (Z : L) :
    randomValuation.outerSub (action m Z) = randomValuation.outerSub Z := by
  have le (Y : L) : randomValuation.outerSub (action m Y) ≤ randomValuation.outerSub Y := by
    apply le_iInf₂
    intro U h
    change _ ≤ randomValuation U
    rw [← flip_mass m U]
    exact randomValuation.outerSub_le_of_le
      (((action m).monotone (show Y ≤ openSub U from h)).trans (action_open m U).le)
  refine le_antisymm (le Z) ?_
  simpa only [show action m (action m Z) = Z from act_twice m Z] using le (action m Z)

variable (u : X) (inv : flip m u = u)

include inv in
theorem fixed_open : action m (openSub u) = openSub u := by rw [action_open, inv]

include inv in
theorem fixed_closed : action m (closedSub u) = closedSub u := by
  have h := (action m).isCompl_iff.mp (closedSub_isCompl_openSub u)
  rw [fixed_open m u inv] at h
  exact h.left_unique (closedSub_isCompl_openSub _)

private def part (Z : L) : L := (Z ⊓ openSub u) ⊔ (action m Z ⊓ closedSub u)

include inv in
private theorem part_twice (Z : L) : part m u (part m u Z) = Z := by
  unfold part
  rw [map_sup, map_inf, map_inf, fixed_open m u inv, fixed_closed m u inv,
    show action m (action m Z) = Z from act_twice m Z, inf_sup_right, inf_sup_right]
  simp only [inf_assoc, inf_idem, openSub_inf_closedSub_eq_bot,
    (closedSub_isCompl_openSub u).inf_eq_bot, inf_bot_eq, bot_sup_eq, sup_bot_eq]
  rw [← inf_sup_left, openSub_sup_closedSub, inf_top_eq]

private theorem part_mono : Monotone (part m u) := fun _ _ le =>
  sup_le_sup (inf_le_inf_right _ le) (inf_le_inf_right _ ((action m).monotone le))

/-- Toggle on the invariant closed side of the split only. -/
def switchOn : L ≃o L where
  toFun := part m u
  invFun := part m u
  left_inv := part_twice m u inv
  right_inv := part_twice m u inv
  map_rel_iff' := by
    intro A B
    change part m u A ≤ part m u B ↔ A ≤ B
    exact ⟨fun h => by simpa only [part_twice m u inv] using part_mono m u h,
      fun h => part_mono m u h⟩

theorem twice (Z : L) : switchOn m u inv (switchOn m u inv Z) = Z := part_twice m u inv Z

theorem mass (Z : L) :
    randomValuation.outerSub (switchOn m u inv Z) = randomValuation.outerSub Z := by
  have split (Y : L) : randomValuation.outerSub ((Z ⊓ openSub u) ⊔ (Y ⊓ closedSub u)) =
      randomValuation.outerSub (Z ⊓ openSub u) + randomValuation.outerSub (Y ⊓ closedSub u) := by
    rw [randomValuation.outerSub_modular random_fitted, inf_inf_inf_comm,
      openSub_inf_closedSub_eq_bot, inf_bot_eq, randomValuation.outerSub_bot, add_zero]
  change randomValuation.outerSub (part m u Z) = _
  unfold part
  rw [split, ← fixed_closed m u inv, ← map_inf, action_mass, ← split,
    ← inf_sup_left, openSub_sup_closedSub, inf_top_eq]

theorem fixes (Z : L) (h : closedSub u ≤ Z ∨ Disjoint (closedSub u) Z) :
    switchOn m u inv Z = Z := by
  have e : action m (Z ⊓ closedSub u) = Z ⊓ closedSub u := by
    rcases h with le | d
    · rw [inf_eq_right.mpr le, fixed_closed m u inv]
    rw [d.symm.eq_bot, map_bot]
  rw [map_inf, fixed_closed m u inv] at e
  change part m u Z = _
  unfold part
  rw [e, ← inf_sup_left, openSub_sup_closedSub, inf_top_eq]

theorem fixes_bit (i : ℕ) (hi : i ∉ m) :
    switchOn m u inv (openSub (bit i)) = openSub (bit i) := by
  change part m u _ = _
  unfold part
  rw [action_open, fixed_bit m i hi, ← inf_sup_left, openSub_sup_closedSub, inf_top_eq]

/-- A toggled coordinate becomes nonobservable if the closed side is
nonempty and has empty interior. -/
theorem moves_bit (dense : ∀ v, u ⊓ v = ⊥ → v = ⊥) (proper : u ≠ ⊤)
    (i : ℕ) (hi : i ∈ m) (V : X) : switchOn m u inv (openSub (bit i)) ≠ openSub V := by
  intro eq
  have cut : openSub (V ⊓ flip m (bit i)) = openSub (flip m (bit i)) ⊓ closedSub u := by
    rw [openSub_inf, ← eq]
    change part m u _ ⊓ _ = _
    unfold part
    rw [action_open, inf_sup_right, inf_right_comm, ← openSub_inf,
      (bit_split m i hi).inf_eq_bot, openSub_bot, bot_inf_eq, bot_sup_eq, inf_right_comm, inf_idem]
  have empty : V ⊓ flip m (bit i) = ⊥ := by
    apply dense
    apply bot_unique
    apply openSub_le_openSub_iff.mp
    rw [openSub_inf, cut, openSub_bot]
    exact (inf_le_inf_left _ inf_le_right).trans (openSub_inf_closedSub_eq_bot _).le
  rw [empty, openSub_bot] at cut
  have le : flip m (bit i) ≤ u := openSub_le_openSub_iff.mp
    ((openSub_isCompl_closedSub _).le_left_iff.mpr (disjoint_iff.mpr cut.symm))
  have other := (flip m).monotone le
  rw [flip_twice, inv] at other
  exact proper (top_unique ((bit_split m i hi).sup_eq_top.ge.trans (sup_le other le)))

/-- An invariant dense proper open exists for every set of toggles. -/
def quiet : X := alarm ⊓ flip m alarm

theorem quiet_fixed : flip m (quiet m) = quiet m := by
  rw [quiet, (flip m).map_inf, flip_twice, inf_comm]

theorem quiet_dense (V : X) (h : quiet m ⊓ V = ⊥) : V = ⊥ := by
  rw [quiet, inf_assoc] at h
  have e := congrArg (flip m) (RareBlocks.dense_tail 2 _ h)
  rw [(flip m).map_inf, flip_twice, (flip m).map_bot] at e
  exact (flip_twice m V).symm.trans
    ((congrArg (flip m) (RareBlocks.dense_tail 2 _ e)).trans (flip m).map_bot)

theorem quiet_proper : quiet m ≠ ⊤ := fun e =>
  no_complement ⟨⊥, by rw [top_unique (e.ge.trans inf_le_left)]; exact isCompl_top_bot⟩

end Toggle

/-- The all-bits switch on a particular nonempty closed part. -/
def switch : L ≃o L := Toggle.switchOn _ _ (Toggle.quiet_fixed Set.univ)

theorem switch_mass (Z : L) :
    randomValuation.outerSub (switch Z) = randomValuation.outerSub Z :=
  Toggle.mass _ _ _ Z

def switchNull : Piece ≃o Piece := restrict switch

theorem exists_nonobservable_symmetry :
    ∃ e : Piece ≃o Piece,
      (∀ Z, randomValuation.outerSub (extend e Z) = randomValuation.outerSub Z) ∧
      ∃ U W : X, IsCompl U W ∧ ∀ V, extend e (openSub U) ≠ openSub V := by
  refine ⟨switchNull, ?_⟩
  rw [switchNull, extend_restrict]
  exact ⟨switch_mass, _, _, Toggle.bit_split Set.univ 0 (Set.mem_univ _),
    Toggle.moves_bit _ _ (Toggle.quiet_fixed _) (Toggle.quiet_dense _) (Toggle.quiet_proper _)
      0 (Set.mem_univ _)⟩

end
end CantorSpace.NullPieces
