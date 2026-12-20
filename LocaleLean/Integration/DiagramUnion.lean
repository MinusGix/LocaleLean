/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DiagramBounds
import LocaleLean.Integration.UnionValuations
import LocaleLean.Measure.RandomQuotient

/-! # Countably directed colimits of σ-frame embeddings

The eventual order with stagewise operations carries a canonical
σ-frame structure. Its union witness supplies the universal property,
the construction of laws, and all the comparison theorems for regions.
-/

open Order SigmaCompleteLattice
noncomputable section
namespace SigmaFrame
variable {ι : Type*} [Preorder ι] {X : ι → Type*} [∀ i, SigmaFrame (X i)]
namespace DirectedDiagram
variable (D : DirectedDiagram X) {i j k : ι}


theorem inc_inf (x y : X i) : D.inc i (x ⊓ y) = D.inc i x ⊓ D.inc i y :=
  (D.glb x y).unique (D.bounds _ _).1.choose_spec

theorem inc_join (s : ℕ → X i) :
    D.inc i (σSup s) = σSup fun j => D.inc i (s j) :=
  (D.sequence_lub s).unique (D.seq_bound _).choose_spec

theorem together (a : D.Limit) (s : ℕ → D.Limit) :
    ∃ i, ∃ x : X i, ∃ t : ℕ → X i, D.inc i x = a ∧ (fun j => D.inc i (t j)) = s := by
  obtain ⟨i,u,rfl⟩ := D.one a
  obtain ⟨j,f,h⟩ := D.sequence s
  obtain ⟨k,l,m⟩ := D.common i j
  exact ⟨k,_,fun n => D.step m (f n),D.comm l u,funext fun n => (D.comm _ _).trans (h n)⟩

instance : SigmaFrame D.Limit where
  inf_σSup_le a s := by
    obtain ⟨i,x,t,rfl,rfl⟩ := D.together a s
    simp only [← D.inc_join,← D.inc_inf]
    exact (D.inc_le _ _).mpr (inf_σSup_le _ _)

def hom (i : ι) : X i →σ D.Limit where
  toFun := D.inc i
  map_inf' := D.inc_inf
  map_top' := top_unique (D.high _ _)
  map_bot' := bot_unique (D.low _ _)
  map_σSup' := D.inc_join

theorem injective (i : ι) : Function.Injective (D.hom i) :=
  fun _ _ e => le_antisymm ((D.inc_le _ _).mp e.le) ((D.inc_le _ _).mp e.ge)

def system : DirectedUnion X D.Limit where
  inc := D.hom
  inj := D.injective
  step := D.step
  comm := D.comm
  one := D.one
  upper := D.upper

open SigmaValuation
variable (f : ∀ i, SigmaValuation (X i))
  (m : ∀ {i j} (l : i ≤ j) x, f j (D.step l x) = f i x)

def law (m : ∀ {i j} (l : i ≤ j) x, f j (D.step l x) = f i x) :
    SigmaValuation D.Limit :=
  (D.system.valuation f (fun {_ _} l x => m l x)).exists.choose

theorem law_apply (i : ι) (x : X i) : D.law f m (D.hom i x) = f i x :=
  (D.system.valuation f (fun {_ _} l x => m l x)).exists.choose_spec i x

theorem faithful (h : ∀ i, Random.IsFaithful (f i)) : Random.IsFaithful (D.law f m) := by
  intro a b
  obtain ⟨i,x,y,rfl,rfl⟩ := D.system.pair a b
  intro l e
  apply congrArg (D.system.inc i)
  apply h i _ _ ((D.system.order i _ _).mp l)
  exact (D.law_apply f m i x).symm.trans (e.trans (D.law_apply f m _ _))

end DirectedDiagram
end SigmaFrame
end
