/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableOverlap

/-! # A strict hierarchy of reconstructing orders

Use a single countable family of disjoint events. The joint support
of any positive finite number of them requires exactly that many
regular factors. No nonempty part can be expressed by fewer.
The countable intersection gives a further strict step.
-/

open Order
namespace Order
variable {L : Type*} [Coframe L] {A B C Y T : L} {ι κ : Type*}

/-- Every positive finite number of regular factors is excluded. -/
def withoutFinite (L : Type*) [Coframe L] : Set L :=
  {T | ∀ n : ℕ, T ∈ withoutMeets (Fin (n+1)) L}

theorem withoutFinite_lower (L : Type*) [Coframe L] : IsLowerSet (withoutFinite L) :=
  fun _ _ l h n => withoutMeets_lower _ _ l (h n)

theorem withoutFinite_sub (n : ℕ) : withoutFinite L ⊆ withoutMeets (Fin (n+1)) L :=
  fun _ h => h n

theorem withoutCountable_sub : withoutMeets ℕ L ⊆ withoutFinite L :=
  fun _ h _ => withoutMeets_countable h

theorem withoutMeets_step (n : ℕ) :
    withoutMeets (Fin (n+2)) L ⊆ withoutMeets (Fin (n+1)) L := by
  let p (i : Fin (n+2)) : Fin (n+1) := ⟨min i.val n,by omega⟩
  apply withoutMeets_anti (p := p)
  exact fun i => ⟨i.castSucc,Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))⟩

theorem not_withoutMeets (r : RegularMeet ι A) (n : A ≠ ⊥) : A ∉ withoutMeets ι L :=
  fun h => n (h _ le_rfl r)

end Order

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open LocaleLean.Integration Order
namespace Band
variable (f : Random.IsFaithful μ.val)
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
  {U : ℕ → Band X} (p : Pairwise (fun i j => Disjoint (U i) (U j)))
  (d : ∀ i, A ≤ (U i).support) (n : A ≠ ⊥)
local notation "L" => SigmaSublocale X

def prefixMeet (U : ℕ → Band X) (k : ℕ) := ⨅ i : Fin k, (U i).support

include f g b p in
theorem prefix_lower (k : ℕ) : prefixMeet U (k+2) ∈ withoutMeets (Fin (k+1)) L :=
  disjoint_bound f g b (fun i : Fin (k+2) => U i)
    (fun _ _ h => p (Fin.val_injective.ne h)) (by simp)

include f g n d in
theorem prefix_upper (k : ℕ) : prefixMeet U (k+1) ∉ withoutMeets (Fin (k+1)) L :=
  not_withoutMeets ⟨fun i : Fin (k+1) => (U i).support,fun _ =>
    support_regular f (UniversalExtension.fitted
      (Conditioning.fitted_of_clopens g)) _,rfl⟩ (fun z =>
        n (bot_unique ((le_iInf fun i : Fin (k+1) => d i).trans z.le)))

include f g b p d n

theorem strict_finite (k : ℕ) :
    withoutMeets (Fin (k+2)) L ⊂ withoutMeets (Fin (k+1)) L :=
  (Set.ssubset_iff_of_subset (withoutMeets_step k)).mpr
    ⟨_,prefix_lower f g b p k,prefix_upper f g d n (k+1)⟩

theorem at_limit :
    (⨅ i, (U i).support) ∈ withoutFinite L ∧
      (⨅ i, (U i).support) ∉ withoutMeets ℕ L := by
  refine ⟨fun k => withoutMeets_lower _ _ ?_ (prefix_lower f g b p k),
    not_withoutMeets ⟨_,fun _ => support_regular f
      (UniversalExtension.fitted (Conditioning.fitted_of_clopens g)) _,rfl⟩
        (fun z => n (bot_unique ((le_iInf d).trans z.le)))⟩
  exact le_iInf fun i : Fin (k+2) => iInf_le (fun j => (U j).support) i

theorem strict_countable : withoutMeets ℕ L ⊂ withoutFinite L :=
  (Set.ssubset_iff_of_subset withoutCountable_sub).mpr ⟨_,at_limit f g b p d n⟩

theorem strict_limit (k : ℕ) : withoutFinite L ⊂ withoutMeets (Fin (k+1)) L :=
  (Set.ssubset_iff_of_subset (withoutFinite_sub k)).mpr
    ⟨_,prefix_lower f g b p k,fun h => prefix_upper f g d n (k+1) (h (k+1))⟩

end Band
end SigmaValuation.FiniteLaw
end
