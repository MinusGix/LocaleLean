/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LimitTypes
import LocaleLean.Integration.RowSupport
import LocaleLean.Integration.ProbeClass

/-! # Fewer than continuum many queries leave maximal ambiguity

The hidden logic at which the bound holds is fixed in advance.
Each query returns the entire class of region laws agreeing with the
given law on observable prices, and the class agreeing about zeros.
Even unrestricted queries leave 2^continuum pairwise nonisomorphic
regular logics if fewer than continuum many laws were queried.
-/

namespace CantorSpace.LimitCoin
open Cardinal Filter LimitOpens LimitOpens.Independent NullPieces Observable
open SigmaSublocale (openSub)
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
variable {ι : Type}

def basePrice (ρ : SigmaValuation L) : SigmaValuation (Logic ⊥) :=
  (ρ.reindex splitLogic.sublocales).onOpens

theorem base_eval (ρ : SigmaValuation L) (F : Filter ℕ) (a : Logic F) :
    ρ (presentation F (openSub a)) = basePrice ρ (separated a) := by
  unfold presentation
  rw [OrderIso.trans_apply,separate_open (bot_le : (⊥ : Filter ℕ) ≤ F),separate_bot]
  rfl

theorem class_iff {ρ τ : SigmaValuation L} (F : Filter ℕ) :
    τ ∈ priceClass (opens F) ρ ↔ Agree F (basePrice ρ) (basePrice τ) := by
  constructor
  · intro h a
    rw [← base_eval,← base_eval]
    exact h (Set.mem_range_self a)
  rintro h _ ⟨a,rfl⟩
  rw [Function.comp_apply,base_eval,base_eval]
  exact h a

/-- Every smaller list, however chosen, has the same responses on
a full-sized family of regular presentations of this measured lattice. -/
theorem same_responses (p : ι → SigmaValuation L) (small : #ι < 𝔠) :
    ∃ f : Codes → Filter ℕ,
      (∀ a, IsRegularσFrame (Logic (f a)) ∧ ¬ SigmaFrame.HasCountableBasis (Logic (f a)) ∧
        opens (f a) ⊂ Set.range openSub ∧
        (∀ Z, randomValuation.outerSub (presentation (f a) Z) = (price (f a)).outerSub Z) ∧
        (∀ i, priceClass (opens full) (p i) = priceClass (opens (f a)) (p i) ∧
          nullClass (opens full) (p i) = nullClass (opens (f a)) (p i))) ∧
      ∀ a b, a ≠ b → ¬ Nonempty (Logic (f a) ≃o Logic (f b)) := by
  let q : ι ⊕ ι → SigmaValuation L := Sum.elim p (binaryPart ∘ p)
  have low : #(ι ⊕ ι) < 𝔠 := by
    rw [mk_sum,lift_id]
    exact add_lt_of_lt aleph0_le_continuum small small
  obtain ⟨e,t⟩ := agreement_many random_basis (basePrice ∘ q) low
  let h := rowsFilter ∘ e
  have he : Function.Injective h := spread_injective.comp (Independent.injective.comp e.injective)
  have same (a : Codes) (i) : priceClass (opens full) (q i) = priceClass (opens (h a)) (q i) :=
    Set.ext fun τ => (class_iff _).trans ((t a i (basePrice τ)).trans (class_iff _).symm)
  obtain ⟨g,d⟩ := distinct_subfamily he
  exact ⟨h ∘ g,fun a => ⟨(regular_iff _).mpr (spread_free _),
    (counted _).not.mpr (spread_large _),proper (spread_neBot _),measured (spread_free _),
    fun i => ⟨same _ (.inl i),nullClass_of_binary (same _ (.inr i))⟩⟩,d⟩

theorem small_fails (p : ι → SigmaValuation L) (small : #ι < 𝔠) :
    ∃ S T : Set L, KernelFamily S ∧ KernelFamily T ∧ S ≠ T ∧
      ∀ i, priceClass S (p i) = priceClass T (p i) ∧ nullClass S (p i) = nullClass T (p i) := by
  obtain ⟨f,k,d⟩ := same_responses p small
  let a : Codes := ∅
  let b : Codes := Set.univ
  refine ⟨_,_,KernelFamily.of_iso (presentation (f a)),KernelFamily.of_iso (presentation (f b)),
    fun eq => d a b Set.empty_ne_univ ?_,?_⟩
  · have l := opens_injective eq
    rw [l]
    exact ⟨OrderIso.refl _⟩
  intro i
  have s := (k a).2.2.2.2 i
  have t := (k b).2.2.2.2 i
  exact ⟨s.1.symm.trans t.1,s.2.symm.trans t.2⟩

end
end CantorSpace.LimitCoin
