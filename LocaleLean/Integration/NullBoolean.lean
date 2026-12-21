/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MeasuredSelection
import LocaleLean.Congruence.BooleanParts
import LocaleLean.Integration.NullStructure

/-! # Rare sublocales and the Boolean obstruction

On a faithful fitted space with a finite valuation the null sublocales
are the rare ones. The interval reconstructed from them omits precisely
the regions containing a nonempty closed Boolean sublocale.
-/

namespace Order
variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

/-- A superfluous element relative to r. -/
def RareAt (r a : L) : Prop := ∀ b, r ≤ a ⊔ b → r ≤ b

/-- In the sublocale order this is rarity in the sense of Plewe. -/
def IsRare (a : L) : Prop := RareAt ⊤ a

theorem RareAt.map_iff (e : L ≃o M) (r a : L) : RareAt (e r) (e a) ↔ RareAt r a := by
  constructor
  · intro h b hb
    exact e.le_iff_le.mp (h _ (by rw [← e.map_sup]; exact e.monotone hb))
  intro h b hb
  obtain ⟨x, rfl⟩ := e.surjective b
  rw [← e.map_sup, e.le_iff_le] at hb
  exact e.monotone (h x hb)

theorem IsRare.map_iff (e : L ≃o M) (a : L) : IsRare (e a) ↔ IsRare a := by
  simpa only [IsRare, e.map_top] using RareAt.map_iff e ⊤ a

end Order

namespace Random
open SigmaValuation SigmaSublocale
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]
  (fit : IsFitted X)
include fit

/-- Knowing Ran as a marked lattice element suffices to recover nullity. -/
theorem null_iff_rareAt (A : SigmaSublocale X) :
    μ.outerSub A = 0 ↔ Order.RareAt (ran μ) A := by
  constructor
  · intro h B cov
    have le := (ran_measure μ fit).ge.trans (μ.outerSub_mono cov)
    have eq := μ.outerSub_modular fit A B
    rw [h, zero_add] at eq
    exact _root_.sInf_le (show B ∈ fullMeasureSet μ from le_antisymm (μ.outerSub_le_top _)
      (le.trans ((le_self_add).trans eq.ge)))
  intro h
  apply (null_iff_no_relative_closed μ fit A).mpr
  intro U le
  apply (ran_le_openSub_iff μ fit U).mp
  apply h
  calc
    ran μ = ran μ ⊓ (closedSub U ⊔ openSub U) := by
      rw [(closedSub_isCompl_openSub U).sup_eq_top, inf_top_eq]
    _ ≤ _ := by rw [inf_sup_left]; exact sup_le_sup le inf_le_right

theorem null_iff_rare (faith : IsFaithful μ) (A : SigmaSublocale X) :
    μ.outerSub A = 0 ↔ Order.IsRare A := by
  rw [null_iff_rareAt μ fit, (ran_eq_top_iff μ fit).mpr faith]
  rfl

theorem null_iff_no_complemented (faith : IsFaithful μ) (A : SigmaSublocale X) :
    μ.outerSub A = 0 ↔ ∀ B ≤ A, IsComplemented B → B = ⊥ := by
  constructor
  · rintro h B le ⟨C, c⟩
    have e : C = ⊤ := top_unique ((null_iff_rare μ fit faith A).mp h C
      (c.sup_eq_top.ge.trans (sup_le_sup_right le C)))
    exact c.left_unique (e.symm ▸ isCompl_bot_top)
  intro h
  exact (null_iff_no_closed μ fit faith _).mpr fun u le =>
    (closed_eq_bot_iff u).mp (h _ le ⟨_, closedSub_isCompl_openSub _⟩)

variable (faith : IsFaithful μ)
include faith

/-- The obstruction in the absence of a countable basis. Booleanity is
a property of the restricted frame, independent of the numerical law. -/
theorem le_null_join_iff_no_closed_boolean (A : SigmaSublocale X) :
    A ≤ SupSet.sSup μ.nullPieces ↔
      ∀ v, closedSub v ≤ A → IsBoolean (closedSub v) → v = ⊤ := by
  rw [μ.le_join_null_iff_clear faith.principalIdeals faith.countableMeets]
  constructor
  · intro h v le bool
    have e := (closed_isBoolean_iff faith.principalIdeals v).mp bool
    exact (null_iff_no_closed μ fit faith _).mp (h v (e.ge.trans le)) v e.le
  intro h u le
  exact (null_iff_no_closed μ fit faith _).mpr fun v sub =>
    h v (sub.trans le) ((isBoolean_clear faith.principalIdeals u).mono sub)

/-- Equivalently, the reconstructed region misses every closed Boolean part. -/
theorem le_null_join_iff_avoids_boolean (A : SigmaSublocale X) :
    A ≤ SupSet.sSup μ.nullPieces ↔
      ∀ v, IsBoolean (closedSub v) → A ≤ openSub v := by
  rw [le_null_join_iff_no_closed_boolean μ fit faith]
  constructor
  · intro h v bool
    apply (openSub_isCompl_closedSub v).le_left_iff.mpr
    apply disjoint_iff.mpr
    obtain ⟨w, eq⟩ := closed_of_le_closed_boolean faith.principalIdeals bool
      (show A ⊓ closedSub v ≤ closedSub v from inf_le_right)
    exact eq.trans ((closed_eq_bot_iff w).mpr
      (h w (eq.ge.trans inf_le_left) (bool.mono (eq.ge.trans inf_le_right))))
  intro h v le bool
  exact (closed_eq_bot_iff v).mp (bot_unique
    ((le_inf (le.trans (h v bool)) le_rfl).trans (openSub_inf_closedSub_eq_bot v).le))

/-- An explicit meet formula for the boundary of the reconstructed interval. -/
theorem null_join_eq :
    SupSet.sSup μ.nullPieces =
      InfSet.sInf (openSub '' {v | IsBoolean (closedSub v)}) := by
  refine le_antisymm (_root_.le_sInf ?_) ((le_null_join_iff_avoids_boolean μ fit faith _).mpr ?_)
  · rintro _ ⟨v, hv, rfl⟩
    exact (le_null_join_iff_avoids_boolean μ fit faith _).mp le_rfl v hv
  exact fun v hv => _root_.sInf_le (Set.mem_image_of_mem _ hv)

theorem null_join_eq_top_iff :
    SupSet.sSup μ.nullPieces = ⊤ ↔ ∀ v : X, IsBoolean (closedSub v) → v = ⊤ := by
  rw [← top_le_iff, le_null_join_iff_no_closed_boolean μ fit faith]
  simp

/-- Every sublocale of a Boolean base with a faithful finite law is
closed. Its null poset is a singleton, irrespective of atomlessness. -/
theorem boolean_null_iff (hc : ComplementedLattice X) (Y : SigmaSublocale X) :
    μ.outerSub Y = 0 ↔ Y = ⊥ := by
  obtain ⟨v, rfl⟩ := closed_of_boolean_base faith.principalIdeals hc Y
  exact ⟨fun h => (closed_eq_bot_iff v).mpr
    ((null_iff_no_closed μ fit faith _).mp h v le_rfl), fun h => h.symm ▸ μ.outerSub_bot⟩

end Random
