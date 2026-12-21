/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Nonextension
import LocaleLean.Integration.NullEnvelope

/-! # The missing ideal is the join of all atoms in the completion

This identifies the missing ideal by the order alone. In particular the
almost-open sublocale lattice is not even abstractly isomorphic to the
bounded-join completion. No condition on principal ideals is needed.
-/

namespace Order.BoundedJoinIdeal
variable {L : Type*} [CompleteLattice L] {P : Set L}
  (lower : IsLowerSet P)

include lower in
theorem principal_ne_bot_iff (p : P) : principal p ≠ ⊥ ↔ p.val ≠ ⊥ := by
  have bp : ⊥ ∈ P := lower bot_le p.property
  rw [Ne, ← le_bot_iff, principal_le_iff, mem_bot_iff]
  exact not_congr ⟨fun h => bot_unique (h ⟨⊥, bp⟩),
    fun e q => (show p.val ≤ q.val from e.le.trans bot_le)⟩

include lower in
theorem principal_isAtom_iff (p : P) : IsAtom (principal p) ↔ IsAtom p.val := by
  constructor
  · intro a
    refine ⟨(principal_ne_bot_iff lower p).mp a.1, fun y lt => ?_⟩
    let q : P := ⟨y, lower lt.le p.property⟩
    have sub : principal q ≤ principal p := principal_le_iff.mpr lt.le
    have ne : principal q ≠ principal p := fun e =>
      lt.not_ge (principal_le_iff.mp e.ge)
    exact not_ne_iff.mp fun h => (principal_ne_bot_iff lower q).mpr h
      (a.2 _ (lt_of_le_of_ne sub ne))
  intro a
  refine ⟨(principal_ne_bot_iff lower p).mpr a.1, fun I lt => bot_unique ?_⟩
  intro q hq
  have sub : q.val ≤ p.val := lt.le hq
  have eq : q.val = ⊥ := (a.le_iff.mp sub).resolve_right fun e =>
    lt.not_ge (principal_le_iff.mpr ((Subtype.ext e : q = p) ▸ hq))
  exact (mem_bot_iff _).mpr fun r => eq.le.trans bot_le

include lower in
/-- For any lower subset of a complete lattice the atoms of its
completion are exactly the principal ideals of ambient atoms in it. -/
theorem isAtom_iff (I : BoundedJoinIdeal P) :
    IsAtom I ↔ ∃ p : P, IsAtom p.val ∧ I = principal p := by
  constructor
  · intro a
    obtain ⟨p, mem, nz⟩ := Set.not_subset.mp (show ¬ I.val ⊆ (⊥ : BoundedJoinIdeal P).val
      from fun h => a.1 (bot_unique h))
    have eq := (a.le_iff.mp (principal_le_iff.mpr mem)).resolve_left
      (fun e => nz (principal_le_iff.mp e.le))
    exact ⟨p, (principal_isAtom_iff lower p).mp (eq.symm ▸ a), eq.symm⟩
  rintro ⟨p, hp, rfl⟩
  exact (principal_isAtom_iff lower p).mpr hp

end Order.BoundedJoinIdeal

namespace CantorSpace.AlmostCoin
open Order BoundedJoinIdeal SigmaSublocale LocaleLean.Integration AlmostOpen
noncomputable section

/-- An atom cannot have a component in the pointless random quotient. -/
theorem atom_mem_missing (p : Piece) (a : IsAtom p.val) : p ∈ missing.val := by
  have dis : p.val ⊓ R = ⊥ := by
    refine (a.le_iff.mp inf_le_left).resolve_right fun eq => ?_
    have le : p.val ≤ R := eq.ge.trans inf_le_right
    exact no_atom_of_coin_map reports _ (((comapOrderIso R).symm.isAtom_iff _).mpr (a.Iic le))
  obtain ⟨B, mem, eq⟩ :=
    price.null_split fit (local_envelope _) (full_complement _) (A := p.val) p.property
  rw [dis, bot_sup_eq] at eq
  exact price.inNullOpen_lower eq.le mem

theorem missing_le_iff (I : BoundedJoinIdeal Piece) :
    missing ≤ I ↔ ∀ J : BoundedJoinIdeal Piece, IsAtom J → J ≤ I := by
  constructor
  · intro h J atom
    obtain ⟨p, a, rfl⟩ := (BoundedJoinIdeal.isAtom_iff price.nullPieces_lower J).mp atom
    exact (principal_le_iff.mpr (atom_mem_missing p a)).trans h
  intro h p hp
  obtain ⟨U, z, sub⟩ := (show p.val ∈ price.inNullOpen from hp)
  let q : Piece := ⟨openSub U, (price.outerSub_openSub U).trans z⟩
  apply I.property.1 (show p ≤ q from sub)
  let S := {r : Piece | r ≤ q ∧ IsAtom r.val}
  apply I.property.2 S
  · intro r hr
    exact principal_le_iff.mp (h _ ((principal_isAtom_iff price.nullPieces_lower r).mpr hr.2))
  refine ⟨fun _ hr => hr.1, fun b hb => ?_⟩
  apply points_le U b.val
  intro x hx
  have le := (Point.kernel_le_open_iff (eval cantorMeasure x) U).mpr hx
  exact hb (show (⟨_, price.nullPieces_lower le q.property⟩ : Piece) ∈ S from
    ⟨le, Point.kernel_atom _⟩)

theorem missing_eq :
    missing = SupSet.sSup {I : BoundedJoinIdeal Piece | IsAtom I} :=
  le_antisymm ((missing_le_iff _).mpr fun _ a => _root_.le_sSup a)
    (_root_.sSup_le fun _ a => (missing_le_iff _).mp le_rfl _ a)

/-- Even after forgetting where the pieces sit, the lattices differ. -/
theorem no_iso : ¬ Nonempty (Region ≃o BoundedJoinIdeal Piece) := by
  rintro ⟨e⟩
  have le : ⊤ ≤ e.symm missing := by
    rw [← point_join cantorMeasure]
    apply _root_.sSup_le
    rintro _ ⟨x, rfl⟩
    exact e.le_symm_apply.mpr ((missing_le_iff _).mp le_rfl _
      ((e.isAtom_iff _).mpr (Point.kernel_atom _)))
  rw [e.le_symm_apply, e.map_top] at le
  exact not_realized ⟨⊤, le_antisymm (le_top.trans le) (fun p _ => show p.val ≤ ⊤ from le_top)⟩

theorem no_greatest : ¬ price.HasGreatestNullOpen :=
  price.no_greatest_of_cover (null_open_cover _ cantorMeasure_singleton)
    (total.trans_ne one_ne_zero)

theorem not_countableMeets_bot :
    ¬ CountableMeetsAt (⊥ : BoundedJoinIdeal Piece) :=
  fun h => no_greatest (price.greatestNullOpen_of_countableMeets (local_envelope _) h)

/-- The completion cannot be the sublocale lattice of any σ-frame. -/
theorem not_sublocale_lattice (X : Type*) [SigmaFrame X] :
    ¬ Nonempty (SigmaSublocale X ≃o BoundedJoinIdeal Piece) :=
  fun ⟨e⟩ => no_greatest (price.greatestNullOpen_of_iso (local_envelope _) e)

end
end CantorSpace.AlmostCoin
