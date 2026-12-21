/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.CoframeMaps

/-! # Countable disjoint sums of σ-locales

Congruences on a countable product of σ-frames decompose
coordinatewise. Reassembling the restrictions uses exactly one
countable join. The projections on regions come from evaluation.
-/

open SigmaCompleteLattice SigmaSublocale
noncomputable section

/-- Opens of a countable disjoint sum, with coordinatewise operations. -/
def SeriesOpens (X : ℕ → Type*) := ∀ i, X i

namespace SeriesOpens
variable {X : ℕ → Type*} [∀ i, SigmaFrame (X i)]
local notation "Y" => SeriesOpens X

instance : SigmaFrame Y where
  toLattice := inferInstanceAs (Lattice (∀ i, X i))
  toBoundedOrder := inferInstanceAs (BoundedOrder (∀ i, X i))
  σSup f i := σSup fun n => f n i
  le_σSup f n i := le_σSup (fun j => f j i) n
  σSup_le f x h i := σSup_le (fun j => f j i) (x i) fun n => h n i
  inf_σSup_le x f i := SigmaFrame.inf_σSup_le (x i) (fun n => f n i)

def evaluate (X : ℕ → Type*) [∀ i, SigmaFrame (X i)] (i : ℕ) : SeriesOpens X →σ X i where
  toFun u := u i
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_top' := rfl
  map_σSup' _ := rfl

def combine {Z : Type*} [SigmaFrame Z] (f : ∀ i, Z →σ X i) : Z →σ Y where
  toFun z i := f i z
  map_inf' x y := funext fun i => (f i).map_inf x y
  map_bot' := funext fun i => (f i).map_bot
  map_top' := funext fun i => (f i).map_top
  map_σSup' a := funext fun i => (f i).map_σSup a

def one (i : ℕ) (x : X i) : Y := fun j => if h : i = j then h ▸ x else ⊥

theorem at_one (i : ℕ) (x : X i) : one i x i = x := by simp [one]

theorem apart {i j : ℕ} (e : i ≠ j) (x : X i) : one i x j = ⊥ := by simp [one,e]

theorem one_inf (i : ℕ) (x y : X i) : one i (x ⊓ y) = one i x ⊓ one i y := by
  funext j
  change _ = one i x j ⊓ one i y j
  by_cases e : i = j
  · subst j
    rw [at_one,at_one,at_one]
  rw [apart e,apart e,apart e,inf_idem]

theorem one_join (i : ℕ) (x : ℕ → X i) :
    one i (σSup x) = σSup fun n => one i (x n) := by
  funext j
  change _ = σSup fun n => one i (x n) j
  by_cases e : i = j
  · subst j
    simp_rw [at_one]
  simp_rw [apart e,σSup_const]

theorem restrict_one (x : Y) (i : ℕ) : x ⊓ one i (⊤ : X i) = one i (x i) := by
  funext j
  change x j ⊓ one i (⊤ : X i) j = _
  by_cases e : i = j
  · subst j
    rw [at_one,at_one,inf_top_eq]
  rw [apart e,apart e,inf_bot_eq]

theorem expand (x : Y) : (σSup fun n => one n (x n)) = x := by
  apply le_antisymm
  · refine σSup_le _ _ fun i => ?_
    rw [← restrict_one]
    exact inf_le_left
  intro i
  exact (at_one i (x i)).ge.trans (le_σSup (fun n => one n (x n)) i i)


def together (Z : ∀ i, SigmaSublocale (X i)) : SigmaSublocale Y where
  rel u v := ∀ i, (Z i).rel (u i) (v i)
  equiv := ⟨fun _ i => (Z i).refl _,fun h i => (Z i).symm (h i),
    fun h k i => (Z i).trans (h i) (k i)⟩
  inf_congr h k i := (Z i).inf_congr (h i) (k i)
  σSup_congr h i := (Z i).σSup_congr (fun n => h n i)

theorem together_rel (Z : ∀ i, SigmaSublocale (X i)) (i : ℕ) (x y : X i) :
    (together Z).rel (one i x) (one i y) ↔ (Z i).rel x y := by
  refine ⟨fun h => ?_,fun h j => ?_⟩
  · simpa only [at_one] using (show (Z i).rel (one i x i) (one i y i) from h i)
  by_cases e : i = j
  · subst j
    rwa [at_one,at_one]
  rw [apart e,apart e]
  exact (Z j).refl _

theorem entry (A : SigmaSublocale Y) (i : ℕ) (x y : X i) :
    (pullback (evaluate X i) A).rel x y ↔ A.rel (one i x) (one i y) := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · let B : SigmaSublocale (X i) := {
      rel u v := A.rel (one i u) (one i v)
      equiv := ⟨fun _ => A.refl _,fun t => A.symm t,fun t l => A.trans t l⟩
      inf_congr := fun t l => by rw [one_inf,one_inf]; exact A.inf_congr t l
      σSup_congr := fun t => by rw [one_join,one_join]; exact A.σSup_congr t }
    have l : B ≤ pullback (evaluate X i) A := by
      apply (gc_directImage_pullback _ _ _).mp
      intro u v r
      change A.rel (one i (u i)) (one i (v i))
      rw [← restrict_one,← restrict_one]
      exact A.inf_congr r (A.refl _)
    exact l x y h
  simpa only [at_one] using (show (pullback (evaluate X i) A).rel
    (one i x i) (one i y i) from pullback_of_rel (evaluate X i) h)

theorem entry_all (A : SigmaSublocale Y) (u v : Y) :
    A.rel u v ↔ ∀ i, (pullback (evaluate X i) A).rel (u i) (v i) := by
  refine ⟨fun h i => pullback_of_rel (evaluate X i) h,fun h => ?_⟩
  rw [← expand u,← expand v]
  exact A.σSup_congr fun i => (entry A i _ _).mp (h i)

def regions : SigmaSublocale Y ≃o (∀ i, SigmaSublocale (X i)) where
  toFun A i := pullback (evaluate X i) A
  invFun := together
  left_inv A := SigmaSublocale.ext fun u v => (entry_all A u v).symm
  right_inv Z := funext fun i => SigmaSublocale.ext fun x y =>
    (entry _ _ _ _).trans (together_rel Z i x y)
  map_rel_iff' := by
    intro A B
    exact ⟨fun l u v h => (entry_all A u v).mpr fun i =>
      l i _ _ ((entry_all B u v).mp h i),fun h _ => pullback_mono _ h⟩

theorem regions_combine {Z : Type*} [SigmaFrame Z] (f : ∀ i, Z →σ X i)
    (A : SigmaSublocale Z) (i : ℕ) :
    regions (pullback (combine f) A) i = pullback (f i) A :=
  (pullback_comp (evaluate X i) (combine f) A).symm

theorem regions_open (u : Y) (i : ℕ) : regions (openSub u) i = openSub (u i) :=
  pullback_openSub _ _

end SeriesOpens
end
