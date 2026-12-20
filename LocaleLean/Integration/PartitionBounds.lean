/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.GapUltrafilter
import LocaleLean.Integration.ClearHitTests

/-! # Beyond countable bases in complemented reconstruction

A missed region needs at least the reaping number of basic opens.
Missing an atom needs at least the ultrafilter number. Only
generation by countable joins is required of the basis.
-/

open LocaleLean.Integration Order Cardinal PartitionCardinal
open SigmaSublocale (clear_below clear_nonempty clear_tests)
universe v

namespace Order.PartitionSum
variable {ι : Type v} {L : Type*} [Coframe L]
  {D : L} {W : ι → L} {f : ℕ → Clopen L} {a : Clopen L}

theorem reaping_bound (h : PartitionSum f a) (m : Misses f a D)
    (t : HitTests D W) : lift.{v} reapingNumber ≤ #ι := by
  refine (lift_le.mpr (h.monochrome m t).reaps.bound).trans ?_
  exact mk_range_le_lift.trans_eq (lift_uzero _)

theorem ultrafilter_bound (h : PartitionSum f a) (m : Misses f a D)
    (t : HitTests D W) (p : IsAtom D) : lift.{v} ultrafilterNumber ≤ #ι := by
  refine (lift_le.mpr (h.free_base m t p).bound).trans ?_
  exact mk_range_le_lift.trans_eq (lift_uzero _)

end Order.PartitionSum

namespace SigmaFrame.IsSigmaBasis
variable {ι : Type v} {X : Type*} [SigmaFrame X] {b : ι → X}
  {f : ℕ → Clopen (SigmaSublocale X)} {a : Clopen (SigmaSublocale X)}
  {D : SigmaSublocale X}

theorem missed (s : IsSigmaBasis b) (h : PartitionSum f a)
    (m : PartitionSum.Misses f a D) : lift.{v} reapingNumber ≤ #ι :=
  (h.reaping_bound (m.mono (clear_below D) (clear_nonempty m.ne))
    (clear_tests _ s)).trans (mk_subtype_le _)

theorem missed_atom (s : IsSigmaBasis b) (h : PartitionSum f a)
    (m : PartitionSum.Misses f a D) (p : IsAtom D) :
    lift.{v} ultrafilterNumber ≤ #ι := by
  have e := (p.le_iff.mp (clear_below D)).resolve_left (clear_nonempty m.ne)
  have t := clear_tests (generalizedClosedStar D) s
  rw [e] at t
  exact (h.ultrafilter_bound m t p).trans (mk_subtype_le _)

theorem sound (s : IsSigmaBasis b) (k : #ι < lift.{v} reapingNumber) :
    PartitionSound (SigmaSublocale X) := by
  intro w a h
  by_contra r
  obtain ⟨_,m⟩ := h.failure.mp r
  exact k.not_ge (s.missed h m)

theorem atomic_sound (s : IsSigmaBasis b) (z : IsAtomic (SigmaSublocale X))
    (k : #ι < lift.{v} ultrafilterNumber) : PartitionSound (SigmaSublocale X) := by
  intro w a h
  by_contra r
  obtain ⟨D,m⟩ := h.failure.mp r
  obtain ⟨E,p,e⟩ := (eq_bot_or_exists_atom_le D).resolve_left m.ne
  exact k.not_ge (s.missed_atom h (m.mono e p.ne_bot) p)

noncomputable def recover (s : IsSigmaBasis b) (k : #ι < lift.{v} reapingNumber) :
    SigmaSublocale X ≃o (PartitionIdeal (Clopen (SigmaSublocale X)))ᵒᵈ :=
  PartitionIdeal.recover (basis_regions X) SigmaSublocale.countableMeets_bot (s.sound k)

noncomputable def atomicRecover (s : IsSigmaBasis b) (z : IsAtomic (SigmaSublocale X))
    (k : #ι < lift.{v} ultrafilterNumber) :
    SigmaSublocale X ≃o (PartitionIdeal (Clopen (SigmaSublocale X)))ᵒᵈ :=
  PartitionIdeal.recover (basis_regions X) SigmaSublocale.countableMeets_bot (s.atomic_sound z k)

end SigmaFrame.IsSigmaBasis
