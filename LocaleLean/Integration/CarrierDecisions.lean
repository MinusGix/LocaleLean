/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BinaryOverlaps

/-! # Refining finitely many carriers by event decisions

The support of a binary union is the union of the two supports.
For each of finitely many rows choose a side so that the joint
intersection remains nonempty. The choices may differ between rows.
-/

open Order
namespace Order
variable {L : Type*} [Coframe L] {ι : Type*}

/-- Decide one finite family of binary choices while retaining a
nonzero lower bound. Only finite distributivity is required. -/
theorem choose_nonzero [Finite ι] (A B : ι → L) (h : (⨅ i, A i ⊔ B i) ≠ ⊥) :
    ∃ f : ι → Bool, (⨅ i, if f i then A i else B i) ≠ ⊥ := by
  classical
  let := Fintype.ofFinite ι
  let W (s : Finset ι) (f : ι → Bool) (i : ι) :=
    if i ∈ s then (if f i then A i else B i) else A i ⊔ B i
  have step (s : Finset ι) : ∃ f, (⨅ i, W s f i) ≠ ⊥ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => true,by simpa [W]⟩
    | @insert i s k ih =>
      obtain ⟨f,n⟩ := ih
      let C := ⨅ j, ⨅ _ : j ≠ i, W s f j
      have e : C ⊓ (A i ⊔ B i) ≠ ⊥ := by
        intro l
        apply n
        refine bot_unique ((le_inf (le_iInf fun j => le_iInf fun _ => iInf_le _ j)
          ((iInf_le _ i).trans ?_)).trans l.le)
        simp [W,k]
      have go (a : Bool) (l : C ⊓ (if a then A i else B i) ≠ ⊥) :
          ∃ g, (⨅ j, W (insert i s) g j) ≠ ⊥ := by
        let g := Function.update f i a
        refine ⟨g,fun m => l (bot_unique ((le_iInf ?_).trans m.le))⟩
        intro j
        by_cases y : j = i
        · subst j
          simp [W,g]
        have p : C ≤ W s f j := iInf₂_le j y
        simpa [W,y,g] using inf_le_left.trans p
      rw [inf_sup_left] at e
      by_cases u : C ⊓ A i = ⊥
      · exact go false (by simpa [u] using e)
      exact go true u
  obtain ⟨f,m⟩ := step Finset.univ
  exact ⟨f,by simpa [W] using m⟩

end Order
open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open LocaleLean.Integration Order
namespace Band
variable {ι κ : Type*} [Finite ι]

theorem refine_one (R : ι → Band X) (n : (⨅ i, (R i).support) ≠ ⊥) (U : Band X) :
    ∃ V : ι → Band X, V ≤ R ∧ (⨅ i, (V i).support) ≠ ⊥ ∧
      ∀ i, V i ≤ U ∨ V i ≤ Uᶜ := by
  let a i := R i ⊓ U
  let b i := R i ⊓ Uᶜ
  have c (i) : (a i).support ⊔ (b i).support = (R i).support := by
    rw [← support_sup]
    unfold a b
    rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  obtain ⟨f,k⟩ := choose_nonzero (fun i => (a i).support) (fun i => (b i).support)
    (by simpa only [c] using n)
  refine ⟨fun i => if f i then a i else b i,fun i => ?_,?_,fun i => ?_⟩
  · dsimp only
    split <;> exact inf_le_left
  · simpa only [apply_ite support] using k
  dsimp only
  split
  · exact Or.inl inf_le_right
  exact Or.inr inf_le_right

theorem refine_finite [Finite κ] (R : ι → Band X) (n : (⨅ i, (R i).support) ≠ ⊥)
    (U : κ → Band X) :
    ∃ V : ι → Band X, V ≤ R ∧ (⨅ i, (V i).support) ≠ ⊥ ∧
      ∀ j i, V i ≤ U j ∨ V i ≤ (U j)ᶜ := by
  classical
  let := Fintype.ofFinite κ
  have step (s : Finset κ) :
      ∃ V : ι → Band X, V ≤ R ∧ (⨅ i, (V i).support) ≠ ⊥ ∧
        ∀ j ∈ s, ∀ i, V i ≤ U j ∨ V i ≤ (U j)ᶜ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨R,le_rfl,n,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨V,l,t,d⟩ := ih
      obtain ⟨W,k,o,p⟩ := refine_one V t (U j)
      refine ⟨W,k.trans l,o,fun z m i => ?_⟩
      rcases Finset.mem_insert.mp m with rfl|q
      · exact p i
      exact (d z q i).imp ((k i).trans) ((k i).trans)
  obtain ⟨V,l,t,d⟩ := step Finset.univ
  exact ⟨V,l,t,fun j => d j (Finset.mem_univ j)⟩

end Band
end SigmaValuation.FiniteLaw
end
