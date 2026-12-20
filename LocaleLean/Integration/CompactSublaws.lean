/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FiniteLaw

/-! # Compactness of sublaws for pointwise convergence

Each order interval from zero to a finite law is compact. Its
pointwise closure already satisfies σ-continuity by the uniform
increment bound, so only closed finite conditions need to be imposed.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
variable (μ : FiniteLaw X)

def sublaws := {g : X → ℝ≥0∞ | ∃ ν : FiniteLaw X, ν ≤ μ ∧ ∀ x, g x = ν x}

theorem dominated_continuous {g : X → ℝ≥0∞} (m : Monotone g)
    (d : ∀ a b, a ≤ b → g b + μ a ≤ μ b + g a)
    (u : ℕ → X) (k : Monotone u) : g (σSup u) = ⨆ i, g (u i) := by
  refine le_antisymm ?_ (iSup_le fun i => m (le_σSup _ i))
  apply (ENNReal.add_le_add_iff_left (μ.ne_top (σSup u))).mp
  rw [add_comm,μ.val.σcontinuous k,ENNReal.add_iSup]
  apply iSup_le
  intro i
  exact (d _ _ (le_σSup u i)).trans
    (add_le_add (μ.val.σcontinuous k).le (le_iSup (fun j => g (u j)) i))

theorem mem_sublaws (g : X → ℝ≥0∞) :
    g ∈ μ.sublaws ↔ g ⊥ = 0 ∧ (∀ a b, a ≤ b → g a ≤ g b) ∧
      (∀ a b, g a + g b = g (a ⊔ b) + g (a ⊓ b)) ∧
      (∀ a b, a ≤ b → g b + μ a ≤ μ b + g a) := by
  constructor
  · rintro ⟨ν,l,k⟩
    simp only [k]
    exact ⟨ν.bot,fun _ _ e => ν.mono e,ν.val.modular,fun _ _ e => increment l e⟩
  rintro ⟨z,m,k,d⟩
  have s : Monotone g := fun _ _ => m _ _
  have b : g ⊤ ≤ μ ⊤ := by simpa [z] using d ⊥ ⊤ bot_le
  let ν : SigmaValuation X := {
    toFun := g
    map_bot' := z
    monotone' := s
    modular' := k
    σcontinuous' := μ.dominated_continuous s d }
  exact ⟨⟨ν,⟨ne_top_of_le_ne_top (μ.ne_top _) b⟩⟩,fun {a b} => d a b,fun _ => rfl⟩

private theorem closed_forall {A : Type*} [TopologicalSpace A]
    {I : Sort*} {P : A → I → Prop} (k : ∀ i, IsClosed {a | P a i}) :
    IsClosed {a | ∀ i, P a i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter k

theorem compact_sublaws : IsCompact μ.sublaws := by
  change IsCompact {g | g ∈ μ.sublaws}
  simp_rw [μ.mem_sublaws]
  apply IsClosed.isCompact
  rw [Set.ofPred_and,Set.ofPred_and,Set.ofPred_and]
  refine (isClosed_eq (continuous_apply _) continuous_const).inter (IsClosed.inter ?_
    (IsClosed.inter ?_ ?_))
  · exact closed_forall fun a => closed_forall fun b => closed_forall fun _ =>
      isClosed_le (continuous_apply a) (continuous_apply b)
  · exact closed_forall fun a => closed_forall fun b =>
      isClosed_eq ((continuous_apply a).add (continuous_apply b))
        ((continuous_apply (a ⊔ b)).add (continuous_apply (a ⊓ b)))
  exact closed_forall fun a => closed_forall fun b => closed_forall fun _ =>
    isClosed_le ((continuous_apply b).add continuous_const)
      (continuous_const.add (continuous_apply a))

theorem realize_sublaw {ι : Type*} (g : ι → X) (r : ι → ℝ≥0∞)
    (k : ∀ s : Finset ι, ∃ ν : FiniteLaw X, ν ≤ μ ∧ ∀ i ∈ s, ν (g i) = r i) :
    ∃ ν : FiniteLaw X, ν ≤ μ ∧ ∀ i, ν (g i) = r i := by
  let C (i) := {f : X → ℝ≥0∞ | f (g i) = r i}
  have c (i) : IsClosed (C i) := isClosed_eq (continuous_apply _) continuous_const
  have n (s : Finset ι) : (μ.sublaws ∩ ⋂ i ∈ s, C i).Nonempty := by
    obtain ⟨ν,l,v⟩ := k s
    exact ⟨fun x => ν x,⟨ν,l,fun _ => rfl⟩,Set.mem_iInter₂.mpr v⟩
  obtain ⟨f,⟨ν,l,e⟩,a⟩ := μ.compact_sublaws.inter_iInter_nonempty C c n
  exact ⟨ν,l,fun i => (e _).symm.trans (Set.mem_iInter.mp a i)⟩

end SigmaValuation.FiniteLaw
end
