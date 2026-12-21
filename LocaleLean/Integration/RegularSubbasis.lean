/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ClearHitTests
import LocaleLean.SigmaFrame.Regular

/-! # Regularity and basis bounds checked on generators

An open is generated from a family by rather-below elements if the
corresponding generators belong to no σ-ideal excluding the open.
For a family closed under meets this propagates through all operations.
-/

open SigmaFrame SigmaCompleteLattice
noncomputable section
namespace SigmaFrame
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {ι κ : Type*}

def BasedInside (b : ι → X) (u : X) :=
  ∀ I : SigmaIdeal X, (∀ i, b i ≺σ u → b i ∈ I) → u ∈ I

namespace BasedInside
variable {b : ι → X} {u v : X}

def sectionIdeal (J : SigmaIdeal X) (a : X) : SigmaIdeal X where
  carrier := {x | x ⊓ a ∈ J}
  down_closed _ _ h k := J.down_closed' (inf_le_inf_right a h) k
  bot_mem := by simpa using J.bot_mem'
  σSup_mem f h := by
    change σSup f ⊓ a ∈ J
    rw [σSup_inf_eq]
    exact J.σSup_mem' h

theorem meet (c : ∀ i j, ∃ k, b k = b i ⊓ b j)
    (a : BasedInside b u) (d : BasedInside b v) : BasedInside b (u ⊓ v) := by
  intro I h
  apply a (sectionIdeal I v)
  intro i l
  change b i ⊓ v ∈ I
  rw [inf_comm]
  apply d (sectionIdeal I (b i))
  intro j k
  obtain ⟨n,e⟩ := c j i
  change b j ⊓ b i ∈ I
  rw [← e]
  apply h
  rw [e,inf_comm]
  exact l.inf_congr k

theorem union (a : BasedInside b u) (d : BasedInside b v) : BasedInside b (u ⊔ v) :=
  fun I h => I.sup_mem (a I fun i l => h i (l.le_of_le_right le_sup_left))
    (d I fun i l => h i (l.le_of_le_right le_sup_right))

theorem join {f : ℕ → X} (a : ∀ n, BasedInside b (f n)) : BasedInside b (σSup f) :=
  fun I h => I.σSup_mem f fun n => a n I fun i l => h i (l.le_of_le_right (le_σSup f n))

theorem monotone {c : κ → X} (e : ∀ i, ∃ j, c j = b i) (h : BasedInside b u) :
    BasedInside c u := by
  intro I d
  apply h
  intro i l
  obtain ⟨j,w⟩ := e i
  rw [← w] at l ⊢
  exact d j l

theorem map (a : BasedInside b u) (g : X →σ Y) : BasedInside (g ∘ b) (g u) := by
  intro I d
  apply a (g.idealPullback I)
  rintro i ⟨z,e,f⟩
  apply d
  exact ⟨g z,by rw [Function.comp_apply,← g.map_inf,e,g.map_bot],
    by rw [← g.map_sup,f,g.map_top]⟩

theorem of_regular [IsRegularσFrame X] (s : IsSigmaBasis b) (x : X) : BasedInside b x := by
  intro I t
  obtain ⟨f,m,h⟩ := IsRegularσFrame.exists_rather_below x
  exact h.symm ▸ (I.σSup_mem' fun n =>
    s I (f n) fun i l => t i (RatherBelow.le_of_le_left l (m n)))

theorem basis (r : ∀ x, BasedInside b x) : IsSigmaBasis b :=
  fun I a h => r a I fun i k => h i k.le_of_distrib

theorem regular (r : ∀ x, BasedInside b x) : IsRegularσFrame X := by
  constructor
  intro a
  let S := {x | x ≺σ a}
  have g : SigmaIdeal.InGen S a := r a (SigmaIdeal.generated S)
    fun i l => SigmaIdeal.InGen.base l
  obtain ⟨T,l,c,t⟩ := g.exists_countable
  obtain ⟨f,h⟩ := (c.insert ⊥).exists_eq_range (Set.insert_nonempty _ _)
  have k (i) : f i ≺σ a := by
    rcases h.ge (Set.mem_range_self i) with d|d
    · rw [d]
      exact RatherBelow.bot
    exact l d
  refine ⟨f,k,le_antisymm ?_ (σSup_le _ _ fun i => (k i).le_of_distrib)⟩
  refine SigmaIdeal.mem_principal.mp
    (SigmaIdeal.generated_le (S := T) (I := SigmaIdeal.principal (σSup f)) ?_ t)
  intro x m
  obtain ⟨i,rfl⟩ := h.le (Set.mem_insert_of_mem ⊥ m)
  exact le_σSup _ _

end BasedInside

end SigmaFrame
end
