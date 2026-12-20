/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Point
import LocaleLean.SigmaSublocale.Generated
import Mathlib.Order.Atoms
import LocaleLean.Congruence.Selection
import LocaleLean.SigmaSublocale.Lindelof

/-! # Points are the atoms of the sublocale lattice

No fittedness or countability hypothesis is required.
-/

namespace Point
open SigmaSublocale
variable {X : Type*} [SigmaFrame X]

/-- An atom makes a yes/no decision on each observable. -/
def ofAtom {Y : SigmaSublocale X} (h : IsAtom Y) : Point X where
  toFun a := Y ≤ openSub a
  map_bot' := propext (by simp [h.ne_bot])
  map_top' := propext (by simp)
  map_inf' a b := propext (by rw [openSub_inf, le_inf_iff]; rfl)
  map_σSup' f := by
    apply propext
    rw [σSup_prop_iff]
    constructor
    · intro le
      by_contra! miss
      apply h.ne_bot
      have eq := inf_openSub_σSup Y f
      rw [inf_eq_left.mpr le] at eq
      refine bot_unique (eq.le.trans (SigmaSublocale.iSup_le _ _ fun i => ?_))
      exact ((h.le_iff.mp inf_le_left).resolve_right
        (fun e => miss i (e.ge.trans inf_le_right))).le
    rintro ⟨i, le⟩
    exact le.trans (openSub_mono (SigmaCompleteLattice.le_σSup f i))

theorem kernel_le_open_iff (p : Point X) (a : X) :
    SigmaSublocale.kernel p ≤ openSub a ↔ p a := by
  rw [le_open_iff_top_rel, SigmaSublocale.mem_kernel, p.map_top]
  exact ⟨fun e => e ▸ trivial, fun h => propext ⟨fun _ => h, fun _ => trivial⟩⟩

theorem kernel_ne_bot (p : Point X) : SigmaSublocale.kernel p ≠ ⊥ := by
  intro e
  have h := (kernel_le_open_iff p ⊥).mp (by rw [e]; exact bot_le)
  rw [p.map_bot] at h
  exact h

theorem kernel_atom (p : Point X) : IsAtom (SigmaSublocale.kernel p) := by
  refine ⟨kernel_ne_bot p, fun Y lt => ?_⟩
  by_contra ne
  have step {a b} (e : Y.rel a b) (ha : p a) : p b := by
    by_contra hb
    have top : Y.rel ⊤ a := lt.le _ _ (show p ⊤ = p a by
      rw [p.map_top]; exact propext ⟨fun _ => ha, fun _ => trivial⟩)
    have bot : Y.rel ⊥ b := lt.le _ _ (show p ⊥ = p b by
      rw [p.map_bot]; exact propext ⟨False.elim, hb⟩)
    have bad := Y.trans bot (Y.symm (Y.trans top e))
    exact ne (bot_unique fun a b _ => Y.rel_of_rel_bot_top bad a b)
  exact lt.not_ge fun _ _ e => propext ⟨step e, step (Y.symm e)⟩

theorem kernel_ofAtom {Y : SigmaSublocale X} (h : IsAtom Y) :
    SigmaSublocale.kernel (ofAtom h) = Y := by
  have le : SigmaSublocale.kernel (ofAtom h) ≤ Y := by
    intro a b e
    apply propext
    change Y ≤ openSub a ↔ Y ≤ openSub b
    rw [le_open_iff_top_rel, le_open_iff_top_rel]
    exact ⟨fun t => Y.trans t e, fun t => Y.trans t (Y.symm e)⟩
  exact (h.le_iff.mp le).resolve_left (kernel_ne_bot _)

/-- The identification of points with minimal nonempty sublocales. -/
def atomEquiv : Point X ≃ {Y : SigmaSublocale X // IsAtom Y} where
  toFun p := ⟨_, kernel_atom p⟩
  invFun Y := ofAtom Y.property
  left_inv p := by
    ext a
    exact kernel_le_open_iff p a
  right_inv Y := Subtype.ext (kernel_ofAtom Y.property)

end Point
