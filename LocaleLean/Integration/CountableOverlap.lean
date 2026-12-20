/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CarrierArity
import LocaleLean.Integration.BoundaryGeneration

/-! # A countable partition whose supports share a prescribed region

For a nonempty rare region admitting countable subcovers, take
countably many tests for containing the region. Each test meets
infinitely many terms of one disjoint sequence. A simultaneous
choice gives countably many disjoint events each supporting the
prescribed region.
-/

namespace Order

theorem split_countably (R : ℕ → ℕ → Prop) (h : ∀ i n, ∃ j ≥ n, R i j) :
    ∃ w : ℕ → ℕ → ℕ, (∀ a i, R i (w a i)) ∧
      ∀ a b i j, w a i = w b j → a = b := by
  choose f ge hit using h
  let k : ℕ → ℕ := Nat.rec (f 0 0) (fun n a => f (n+1).unpair.2 (a+1))
  have m : StrictMono k := strictMono_nat_of_lt_succ fun n => ge (n+1).unpair.2 (k n+1)
  have t : ∀ n, R n.unpair.2 (k n) := by
    rintro (_ | n)
    · exact hit 0 0
    exact hit _ _
  refine ⟨fun a i => k (Nat.pair a i),fun a i => ?_,fun a b i j l => ?_⟩
  · simpa only [Nat.unpair_pair] using t (Nat.pair a i)
  simpa only [Nat.unpair_pair] using congrArg (fun r : ℕ => r.unpair.1) (m.injective l)

theorem complete_partition {M : Type*} [CompleteBooleanAlgebra M]
    (U : ℕ → M) (p : Pairwise (fun i j => Disjoint (U i) (U j))) :
    ∃ V : ℕ → M, U ≤ V ∧ Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (⨆ i, V i) = ⊤ := by
  let V (i : ℕ) := if i = 0 then U 0 ⊔ (⨆ i, U i)ᶜ else U i
  have m (i) : U i ≤ V i := by unfold V; split <;> simp_all
  have d (i) : Disjoint (⨆ j, U j)ᶜ (U i) :=
    isCompl_compl.symm.disjoint.mono_right (le_iSup U i)
  refine ⟨V,m,?_,top_unique
    ((show (⨆ i, U i) ⊔ (⨆ i, U i)ᶜ = ⊤ from sup_compl_eq_top).ge.trans (sup_le
    (iSup_mono m) (le_trans ?_ (le_iSup V 0))))⟩
  · intro i j n
    by_cases e : i = 0
    · subst i
      simpa only [V,ite_eq_left rfl,ite_eq_right n.symm,disjoint_sup_left] using
        And.intro (p n) (d j)
    by_cases o : j = 0
    · subst j
      simpa only [V,ite_eq_left rfl,ite_eq_right e,disjoint_sup_right] using
        And.intro (p n) (d i).symm
    simpa [V,e,o] using p n
  simp [V]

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
local notation "L" => SigmaSublocale X

include f b in
theorem common_support (r : IsRare A) (c : HasCountableSubcover A) (m : A ≠ ⊥) :
    ∃ U : ℕ → Band X, Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      (⨆ i, U i) = ⊤ ∧ ∀ i, A ≤ (U i).support := by
  obtain ⟨W,test⟩ := (countable_hits_iff b m).mp c
  obtain ⟨z,p,q,l⟩ := sequence_missing (basis_regions X) (complemented_ccc f) r
  have t (i j : ℕ) : ∃ a ≥ j, ¬ Disjoint (z a).elt (W i).elt :=
    PartitionSum.frequently q le_top l (W i) ((test A).mp le_rfl i) j
  obtain ⟨w,h,d⟩ := split_countably _ t
  let V (a : ℕ) := ⨆ i, mark X (z (w a i))
  have k : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro a b n
    apply le_compl_iff_disjoint_right.mp
    apply iSup_le
    intro i
    apply le_compl_iff_le_compl.mpr
    apply iSup_le
    intro j
    apply le_compl_iff_disjoint_right.mpr
    exact (p (show w b j ≠ w a i from fun e => n (d b a j i e).symm)).map (mark X)
  obtain ⟨U,u,P,y⟩ := complete_partition V k
  refine ⟨U,P,y,fun a => (test _).mpr fun i s => h a i ?_⟩
  have le : mark X (z (w a i)) ≤ U a := (le_iSup _ i).trans (u a)
  exact s.mono_left ((support_mark f _).ge.trans (support_mono le))

end Band
end SigmaValuation.FiniteLaw
end
