/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MatchingTests

/-! # Embedding a countably based measured logic while covering prescribed tests

A coupling with one basis and an arbitrary list on the other side
gives a measured σ-frame embedding. The image covers the given list.
Preservation of intersections follows from modularity and faithfulness.
-/

namespace LocaleLean.Integration.ClopenCuts
open SigmaValuation SigmaCompleteLattice
noncomputable section
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} {ν : SigmaValuation Y}

namespace Coupling
variable {x : ℕ → Clopen X} {y : ℕ → Clopen Y} (p : Coupling μ ν x y)

theorem lift_one {A : Clopen X} {B : Clopen Y} (h : p.rel A B) :
    p.lift A.elt B.elt :=
  ⟨fun _ => A,fun _ => B,fun _ => h,σSup_const _,σSup_const _⟩

private theorem flatten (f : ℕ → ℕ → Clopen X) (U : ℕ → X)
    (h : ∀ i, σSup (fun j => (f i j).elt) = U i) :
    σSup (fun n => (f n.unpair.1 n.unpair.2).elt) = σSup U := by
  apply le_antisymm
  · exact σSup_le _ _ fun n => (le_σSup (fun j => (f n.unpair.1 j).elt) n.unpair.2).trans
      ((h _).le.trans (le_σSup U _))
  refine σSup_le _ _ fun i => (h i).ge.trans (σSup_le _ _ fun j => ?_)
  simpa only [Nat.unpair_pair] using
    le_σSup (fun n => (f n.unpair.1 n.unpair.2).elt) (Nat.pair i j)

theorem lift_countable {U : ℕ → X} {V : ℕ → Y} (g : ∀ i, p.lift (U i) (V i)) :
    p.lift (σSup U) (σSup V) := by
  choose f t k h l using g
  exact ⟨fun n => f n.unpair.1 n.unpair.2,fun n => t n.unpair.1 n.unpair.2,
    fun _ => k _ _,flatten _ _ h,flatten _ _ l⟩

variable [IsFiniteValuation μ] [IsFiniteValuation ν]

include p in
theorem embedding (fx : Random.IsFaithful μ) (fy : Random.IsFaithful ν)
    (total : μ ⊤ = ν ⊤) (bx : Basis x) :
    ∃ j : X →σ Y, Function.Injective j ∧ (∀ u, μ u = ν (j u)) ∧
      ∀ i, (y i).elt ∈ Set.range j := by
  choose f h using p.left bx
  have unique {u v} (k : p.lift u v) : f u = v :=
    le_antisymm ((p.lift_le_iff fx fy (h u) k).mp le_rfl)
      ((p.lift_le_iff fx fy k (h u)).mp le_rfl)
  have ord (u w) : u ≤ w ↔ f u ≤ f w := p.lift_le_iff fx fy (h u) (h w)
  have cost (u) := p.lift_mass (h u)
  have sup (u w) : f (u ⊔ w) = f u ⊔ f w := unique (p.lift_sup (h u) (h w))
  have inf (u w) : f (u ⊓ w) = f u ⊓ f w := by
    apply fy _ _ (le_inf ((ord _ _).mp inf_le_left) ((ord _ _).mp inf_le_right))
    apply (ENNReal.add_right_inj (ν.measure_ne_top (f u ⊔ f w))).mp
    rw [← sup,← cost,← cost,← μ.modular,cost,cost,ν.modular,cost,sup]
  let j : X →σ Y := {
    toFun := f
    map_bot' := unique (p.lift_one p.bot)
    map_top' := fy _ _ le_top ((cost _).symm.trans total)
    map_inf' := inf
    map_σSup' := fun g => unique (p.lift_countable (fun i => h (g i))) }
  refine ⟨j,fun a b e => le_antisymm ((ord a b).mpr e.le) ((ord b a).mpr e.ge),
    cost,fun i => ?_⟩
  obtain ⟨C,m⟩ := p.back i
  exact ⟨C.elt,unique (p.lift_one m)⟩

end Coupling

variable [IsFiniteValuation μ] [IsFiniteValuation ν]

theorem embedding (fx : Random.IsFaithful μ) (fy : Random.IsFaithful ν)
    (total : μ ⊤ = ν ⊤)
    (ax : ∀ A : SigmaSublocale X, ¬ IsAtom A) (ay : ∀ B : SigmaSublocale Y, ¬ IsAtom B)
    (bx : SigmaFrame.HasCountableBasis X) (gx : ClopenGenerated X) (gy : ClopenGenerated Y)
    (v : ℕ → Y) :
    ∃ j : X →σ Y, Function.Injective j ∧ (∀ u, μ u = ν (j u)) ∧
      ∀ n, v n ∈ Set.range j := by
  obtain ⟨x,k⟩ := basis bx gx
  choose z e using fun i => gy (v i)
  let y (n : ℕ) := z n.unpair.1 n.unpair.2
  obtain ⟨p⟩ := coupling (μ := μ) (ν := ν) (congrArg ENNReal.toReal total)
    (fun C _ => cut fx gx ax C) (fun C _ => cut fy gy ay C) x y
  obtain ⟨j,r,m,t⟩ := p.embedding fx fy total k
  choose f g using t
  refine ⟨j,r,m,fun i => ⟨σSup (fun n => f (Nat.pair i n)),?_⟩⟩
  rw [j.map_σSup,← e i]
  exact congrArg σSup (funext fun n => by simpa only [y,Nat.unpair_pair] using g (Nat.pair i n))

end
end LocaleLean.Integration.ClopenCuts
