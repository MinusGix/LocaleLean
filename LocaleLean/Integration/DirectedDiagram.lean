/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StageOrders
import LocaleLean.Integration.DirectedUnion

/-! # Constructing the order of a countably directed union

A diagram of σ-frame embeddings need not be given inside an ambient
σ-frame. Use eventual comparison on its pairs of stages and tests.
The transition maps need not be surjective. The index is a preorder.
-/

open Order SigmaCompleteLattice
noncomputable section
namespace SigmaFrame
variable {ι : Type*} [Preorder ι] {X : ι → Type*} [∀ i, SigmaFrame (X i)]

/-- An abstract nonempty diagram with common upper stages for all
sequences and injective transitions. -/
structure DirectedDiagram {ι : Type*} [Preorder ι] (X : ι → Type*) [∀ i, SigmaFrame (X i)] where
  step : ∀ {i j}, i ≤ j → X i →σ X j
  inj : ∀ {i j} (h : i ≤ j), Function.Injective (step h)
  refl : ∀ i, step (le_refl i) = SigmaFrameHom.id
  comp : ∀ {i j k} (h : i ≤ j) (l : j ≤ k), (step l).comp (step h) = step (h.trans l)
  start : Nonempty ι
  upper : ∀ a : ℕ → ι, ∃ j, ∀ n, a n ≤ j

namespace DirectedDiagram
variable (D : DirectedDiagram X) {i j k : ι}

theorem apply_comp (h : i ≤ j) (l : j ≤ k) (x : X i) :
    D.step l (D.step h x) = D.step (h.trans l) x := by
  exact DFunLike.congr_fun (D.comp h l) x

theorem order (h : i ≤ j) (x y : X i) : D.step h x ≤ D.step h y ↔ x ≤ y :=
  ⟨fun l => inf_eq_left.mp (D.inj h (((D.step h).map_inf _ _).trans (inf_eq_left.mpr l))),
    fun l => (D.step h).monotone l⟩

include D in
theorem common (i j : ι) : ∃ k, i ≤ k ∧ j ≤ k := by
  obtain ⟨k,h⟩ := D.upper fun n => if n = 0 then i else j
  exact ⟨k,h 0,h 1⟩

def arrow (i j : ι) (h : i ≤ j) : X i → X j := D.step h

theorem trans {a b c : Σ i, X i} :
    StageOrder.later D.arrow a b → StageOrder.later D.arrow b c → StageOrder.later D.arrow a c := by
  rintro ⟨i,h,k,p⟩ ⟨j,l,n,q⟩
  obtain ⟨z,d,e⟩ := D.common i j
  have u := (D.step d).monotone p
  have v := (D.step e).monotone q
  unfold arrow at u v
  rw [D.apply_comp,D.apply_comp] at u v
  exact ⟨z,h.trans d,n.trans e,u.trans v⟩

@[ext] structure Limit (D : DirectedDiagram X) where
  stage : StageOrder D.arrow

instance : PartialOrder D.Limit := PartialOrder.lift Limit.stage (fun _ _ h => Limit.ext h)

def inc (i : ι) (a : X i) : D.Limit := ⟨StageOrder.atStage D.arrow i a⟩

theorem one (a : D.Limit) : ∃ i, ∃ x, D.inc i x = a := by
  rcases a with ⟨⟨_,⟨i,x⟩,rfl⟩⟩
  exact ⟨i,x,rfl⟩

theorem compare (x : X i) (y : X j) : D.inc i x ≤ D.inc j y ↔
    ∃ k, ∃ h : i ≤ k, ∃ l : j ≤ k, D.step h x ≤ D.step l y :=
  ⟨fun h => h (show StageOrder.later D.arrow ⟨i,x⟩ ⟨i,x⟩ from
      ⟨i,le_rfl,le_rfl,le_rfl⟩),fun l _ e => D.trans e l⟩

theorem inc_le (x y : X i) : D.inc i x ≤ D.inc i y ↔ x ≤ y := by
  rw [D.compare]
  exact ⟨fun ⟨_,l,_,e⟩ => (D.order l _ _).mp e,
    fun e => ⟨i,le_rfl,le_rfl,(D.step le_rfl).monotone e⟩⟩

theorem comm (l : i ≤ j) (x : X i) : D.inc j (D.step l x) = D.inc i x := by
  have e := D.apply_comp l le_rfl x
  exact le_antisymm ((D.compare _ _).mpr ⟨j,le_rfl,l,e.le⟩)
    ((D.compare _ _).mpr ⟨j,l,le_rfl,e.ge⟩)

theorem compare_at (x : X i) (y : X j) (h : i ≤ k) (l : j ≤ k) :
    D.inc i x ≤ D.inc j y ↔ D.step h x ≤ D.step l y := by
  rw [← D.inc_le,D.comm,D.comm]

theorem pair (a b : D.Limit) : ∃ i, ∃ x y, D.inc i x = a ∧ D.inc i y = b := by
  obtain ⟨i,x,rfl⟩ := D.one a
  obtain ⟨j,y,rfl⟩ := D.one b
  obtain ⟨k,h,l⟩ := D.common i j
  exact ⟨k,_,_,D.comm h x,D.comm l y⟩

theorem sequence (f : ℕ → D.Limit) :
    ∃ i, ∃ g : ℕ → X i, ∀ n, D.inc i (g n) = f n := by
  choose a x hx using fun n => D.one (f n)
  obtain ⟨j,h⟩ := D.upper a
  exact ⟨j,fun n => D.step (h n) (x n),fun n => (D.comm _ _).trans (hx n)⟩

end DirectedDiagram
end SigmaFrame
end
