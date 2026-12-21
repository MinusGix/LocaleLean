/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RowAgreement
import LocaleLean.Integration.IndependentRows

/-! # Few price comparisons use few filter generators

One fixed filter has the following property. For any list of fewer
than continuum many laws on the separated sum, there are 2^continuum
many filters with identical agreement classes for every listed law.
-/

open scoped ENNReal
open Filter SigmaValuation SigmaCompleteLattice
noncomputable section
namespace LimitOpens
variable {X : Type*} [SigmaFrame X] {F G : Filter ℕ}
variable {μ ν : SigmaValuation (LimitOpens ⊥ X)} {x y : X}

namespace Independent
open Cardinal

def rowsFilter (K : Codes) := spread (system K)

abbrev full := rowsFilter Set.univ

theorem full_le (K : Codes) : full ≤ rowsFilter K := by
  intro S s
  exact ⟨s.1,anti (Set.subset_univ K) s.2⟩

theorem spread_support {S : Set ℕ} (h : S ∈ full) :
    ∃ U : Codes, U.Finite ∧ ∀ K, U ⊆ K → S ∈ rowsFilter K := by
  obtain ⟨U,c,d⟩ := support (K := Set.univ) h.2
  exact ⟨U,c,fun K k => ⟨h.1,d K k⟩⟩

theorem visible_support (μ : SigmaValuation (LimitOpens ⊥ X)) (x : X) :
    ∃ U : Codes, U.Finite ∧ ∀ K, U ⊆ K → Visible full μ x → Visible (rowsFilter K) μ x := by
  by_cases v : Visible full μ x
  · obtain ⟨S,s,f⟩ := v
    obtain ⟨U,c,d⟩ := spread_support s
    exact ⟨U,c,fun K k _ => ⟨S,d K k,f⟩⟩
  exact ⟨∅,Set.finite_empty,fun _ _ h => (v h).elim⟩

theorem agreement_support (b : SigmaFrame.HasCountableBasis X)
    (μ : SigmaValuation (LimitOpens ⊥ X)) :
    ∃ U : Codes, U.Countable ∧ ∀ K, U ⊆ K → ∀ ν,
      Agree full μ ν ↔ Agree (rowsFilter K) μ ν := by
  obtain ⟨s,g⟩ := b
  choose U c m using fun i => visible_support μ (s i)
  refine ⟨⋃ i, U i,Set.countable_iUnion fun i => (c i).countable,fun K k ν => ⟨?_,?_⟩⟩
  · exact fun h a => h (loosen (full_le K) a)
  exact Agree.transfer g fun i => m i K ((Set.subset_iUnion U i).trans k)

variable {ι : Type}

/-- The indistinguishable filters can all be chosen as subfamilies
of one fixed filter, independently of the list of laws. -/
theorem agreement_many (b : SigmaFrame.HasCountableBasis X)
    (p : ι → SigmaValuation (LimitOpens ⊥ X)) (small : #ι < 𝔠) :
    ∃ f : Codes ↪ Codes, ∀ a i ν, Agree full (p i) ν ↔ Agree (rowsFilter (f a)) (p i) ν := by
  choose U c m using fun i => agreement_support b (p i)
  obtain ⟨f,h⟩ := vary (small_union U c small)
  exact ⟨f,fun a i => m i _ ((Set.subset_iUnion U i).trans (h a))⟩

end Independent

end LimitOpens
end
