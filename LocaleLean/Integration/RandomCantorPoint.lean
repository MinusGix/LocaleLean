/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RandomCantor
import LocaleLean.Point

/-! # The random Cantor quotient has no σ-frame points

A point chooses a bit at each coordinate. The complement of the resulting
sequence is the countable join of all coordinate disagreements. This join
is top on the quotient, but the point rejects every summand.
-/

namespace CantorSpace
open TopologicalSpace SigmaCompleteLattice

/-- Deleting a singleton gives the whole random locale. -/
theorem randomMap_openCompl (x : ℕ → Bool) : randomMap (openCompl x) = ⊤ := by
  rw [← randomMap.map_top]
  exact (SigmaSublocale.Quotient.mk_eq_mk.mpr (ran_rel_top_openCompl x)).symm

/-- Even a point given abstractly as a σ-frame homomorphism is impossible. -/
theorem randomOpens_no_points : IsEmpty (Point RandomOpens) := by
  classical
  constructor
  intro p
  let q := p.comp randomMap
  let x : ℕ → Bool := fun i => decide (q (headsEvent i).elt)
  let D : ℕ → Opens (ℕ → Bool) := fun i =>
    if q (headsEvent i).elt then (headsEvent i).compl else (headsEvent i).elt
  have rejected (i : ℕ) : ¬ q (D i) := by
    dsimp only [D]
    split
    · rename_i h
      intro hc
      have hh : q ((headsEvent i).elt ⊓ (headsEvent i).compl) := by
        rw [q.map_inf]
        exact ⟨h, hc⟩
      rw [(headsEvent i).isCompl'.disjoint.eq_bot, q.map_bot] at hh
      exact hh
    · assumption
  have cover : openCompl x = σSup D := by
    change openCompl x = ⨆ i, D i
    apply SetLike.ext
    intro y
    rw [Opens.mem_iSup]
    change y ≠ x ↔ _
    rw [Function.ne_iff]
    apply exists_congr
    intro i
    by_cases h : q (headsEvent i).elt
    · have hc : y ∈ (headsEvent i).compl ↔ y ∉ (headsEvent i).elt := Iff.rfl
      simp only [D, ite_eq_left h, hc, mem_headsEvent, x, decide_eq_true h, ne_eq]
    · simp [D, x, h]
  have ht : q (openCompl x) := by
    change p (randomMap (openCompl x))
    rw [randomMap_openCompl, p.map_top]
    trivial
  rw [cover, q.map_σSup, Point.σSup_prop_iff] at ht
  obtain ⟨i, hi⟩ := ht
  exact rejected i hi

end CantorSpace
