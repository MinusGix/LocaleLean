/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LimitQuestions
import LocaleLean.Integration.NullSize

/-! # Exact number of agreement classes needed to distinguish logics

On the random coin lattice the continuum is both sufficient and
necessary, even when both price and zero classes can be requested
together. The upper bound uses only principal zero-infinity tests.
-/

namespace CantorSpace.LimitCoin
open Cardinal Filter LimitOpens LimitOpens.Independent NullPieces Observable
open SigmaSublocale (openSub)
open NoAlarm
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
variable {ι : Type}

theorem query_lower (p : ι → SigmaValuation L)
    (d : ∀ S T : Set L, KernelFamily S → KernelFamily T →
      (∀ i, priceClass S (p i) = priceClass T (p i) ∧
        nullClass S (p i) = nullClass T (p i)) → S = T) : 𝔠 ≤ #ι := by
  by_contra! h
  obtain ⟨S,T,s,t,k,e⟩ := small_fails p h
  exact k (d S T s t e)

theorem price_lower (p : ι → SigmaValuation L) (d : Distinguishes p) : 𝔠 ≤ #ι :=
  query_lower p fun S T s t h => d S T s t fun i => (h i).1

theorem null_lower (p : ι → SigmaValuation L) (d : DistinguishesNulls p) : 𝔠 ≤ #ι :=
  query_lower p fun S T s t h => d S T s t fun i => (h i).2

theorem complemented_codes : Nonempty (Complemented L ↪ Set ℕ) := by
  obtain ⟨f⟩ := BlockCodes.open_codes
  have g (Z : Complemented L) : Z.val.IsGDelta :=
    SigmaSublocale.gdelta_of_complemented random_fitted Z.property
  unfold SigmaSublocale.IsGDelta at g
  choose U eq using g
  let code (Z : Complemented L) := {n : ℕ | n.unpair.2 ∈ f (U Z n.unpair.1)}
  refine ⟨⟨code,fun A B h => ?_⟩⟩
  have same : U A = U B := by
    funext i
    apply f.injective
    ext j
    simpa only [code,Set.mem_ofPred_eq,Nat.unpair_pair] using Set.ext_iff.mp h (Nat.pair i j)
  apply Subtype.ext
  rw [eq A,eq B,same]

theorem question_count :
    #(Complemented L) = 𝔠 ∧ Distinguishes (@questions L _) ∧
    DistinguishesNulls (@questions L _) := by
  obtain ⟨e⟩ := complemented_codes
  exact ⟨le_antisymm ((Cardinal.mk_le_of_injective e.injective).trans_eq Cardinal.mk_set_nat)
    (price_lower _ (questions_suffice L)),questions_suffice _,null_questions_suffice _⟩

/-- The same coding supplies the sharp upper bound on the set of
possible families, including nonfitted ones. -/
theorem family_count : #({S : Set L // KernelFamily S}) = 2 ^ 𝔠 := by
  let code (S : {S : Set L // KernelFamily S}) := {x : Complemented L | x.val ∈ S.val}
  have inj : Function.Injective code := by
    intro S T e
    apply Subtype.ext
    ext x
    exact ⟨fun m => (Set.ext_iff.mp e ⟨x,S.property.complemented x m⟩).mp m,
      fun m => (Set.ext_iff.mp e ⟨x,T.property.complemented x m⟩).mpr m⟩
  let f (a : Codes) : {S : Set L // KernelFamily S} :=
    ⟨opens (rowsFilter a),KernelFamily.of_iso _⟩
  have lo : Function.Injective f :=
    fun _ _ h => Independent.injective (spread_injective (opens_injective (congrArg Subtype.val h)))
  refine le_antisymm ((mk_le_of_injective inj).trans_eq ?_) ?_
  · rw [mk_set,question_count.1]
  have m : #Codes = 2 ^ 𝔠 := by rw [mk_set,show #Index = 𝔠 from mk_set_nat]
  exact m.ge.trans (mk_le_of_injective lo)

end
end CantorSpace.LimitCoin
