/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandBoundary

/-! # Locally deciding an event by an observable difference

For a faithful finite presentation, start at any proper open u. A band
is marked exactly if one can enlarge u strictly to v so the new part
lies on one side of the band or the other. A failed test supplies the
least dense part of a closed sublocale inside its boundary.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open LocaleLean.Integration Order
namespace Band
variable {Y : Type*} [SigmaFrame Y] {a b : Clopen (SigmaSublocale X)}
  {g : CompleteLatticeHom (Band Y) (Band X)}
open SigmaSublocale
variable {U : Band X} {u v : X}

/-- The event of passing v but not u. -/
def increment (u v : X) := observations X v ⊓ (observations X u)ᶜ

theorem principal_event (l : u ≤ v) :
    ofRegion (principalCongr u v) = (increment u v)ᶜ := by
  have i := region_map.isCompl (principalCongr_isCompl l)
  rw [region_inf,(region_map.isCompl (closedSub_isCompl_openSub u)).eq_compl] at i
  exact i.eq_compl

theorem support_rel (l : u ≤ v) :
    U.support.rel u v ↔ increment u v ≤ Uᶜ := by
  rw [← le_principalCongr_iff,support_le,principal_event l,le_compl_iff_le_compl]

theorem clear_support (u : X) (U : Band X) :
    clearCongr (SigmaIdeal.principal u) ≤ U.support ↔
      ∀ v, u < v → ¬ increment u v ≤ Uᶜ := by
  rw [clear_principal_le_iff]
  constructor
  · intro h v l e
    exact l.not_ge (h v (by rw [sup_eq_right.mpr l.le]; exact (support_rel l.le).mpr e))
  intro h v r
  by_contra n
  exact h (u ⊔ v) (lt_of_le_not_ge le_sup_left (fun k => n (le_sup_right.trans k)))
    ((support_rel le_sup_left).mp r)

theorem clear_boundary (u : X) (U : Band X) :
    clearCongr (SigmaIdeal.principal u) ≤ U.boundary ↔
      ∀ v, u < v → ¬ (increment u v ≤ U ∨ increment u v ≤ Uᶜ) := by
  rw [boundary,le_inf_iff,clear_support,clear_support,compl_compl]
  exact ⟨fun h v l t => t.elim (h.2 v l) (h.1 v l),
    fun h => ⟨fun v l t => h v l (.inr t),fun v l t => h v l (.inl t)⟩⟩

theorem local_iff (f : Random.IsFaithful μ.val) :
    U ∈ marks X ↔ ∀ u : X, u ≠ ⊤ → ∃ v, u < v ∧ (increment u v ≤ U ∨ increment u v ≤ Uᶜ) := by
  rw [marked_boundary f]
  constructor
  · intro e u n
    by_contra k
    have h := (clear_boundary u U).mpr fun v l t => k ⟨v,l,t⟩
    rw [e,clear_principal_le_iff] at h
    exact n (top_unique (h ⊤ trivial))
  intro h
  apply bot_unique
  apply SigmaSublocale.le_of_clear_le f.principalIdeals
  intro u t
  by_cases n : u = ⊤
  · rw [n,clear_principal_le_iff]
    exact fun _ _ => le_top
  obtain ⟨v,l,k⟩ := h u n
  exact ((clear_boundary u U).mp t v l k).elim

end Band
end SigmaValuation.FiniteLaw
end
