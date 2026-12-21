/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MissingMarks
import LocaleLean.Integration.CoframeBands

/-! # Localizing a symmetry of the probability bands -/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open LocaleLean.Integration Order
namespace Band
variable {Y : Type*} [SigmaFrame Y] {a b : Clopen (SigmaSublocale X)}
  {g : CompleteLatticeHom (Band Y) (Band X)}
variable {u : CompleteLatticeHom (Band X) (Band X)} {J E Q : Band X}

def localAction (u : CompleteLatticeHom (Band X) (Band X)) (J V : Band X) :=
  u V ⊓ J ⊔ V ⊓ Jᶜ

theorem local_twice (k : Function.Involutive u) (j : u J = J) :
    Function.Involutive (localAction u J) := by
  intro V
  unfold localAction
  rw [SupHomClass.map_sup,map_inf,map_inf,map_neg,j,k]
  simp only [inf_sup_right,inf_assoc,inf_idem,inf_compl_eq_bot,compl_inf_self,
    inf_bot_eq,bot_sup_eq,sup_bot_eq,← inf_sup_left,sup_compl_eq_top,inf_top_eq]

theorem local_mono (u : CompleteLatticeHom (Band X) (Band X)) (J : Band X) :
    Monotone (localAction u J) := fun _ _ h =>
  sup_le_sup (inf_le_inf_right _ (u.asSigma.monotone h)) (inf_le_inf_right _ h)

def localIso (k : Function.Involutive u) (j : u J = J) : Band X ≃o Band X where
  toFun := localAction u J
  invFun := localAction u J
  left_inv := local_twice k j
  right_inv := local_twice k j
  map_rel_iff' := by
    intro A B
    exact ⟨fun h => (local_twice k j A).ge.trans
      ((local_mono u J h).trans (local_twice k j B).le),fun h => local_mono u J h⟩

theorem local_mass {ρ : SigmaValuation (Band X)} (e : ∀ V, ρ (u V) = ρ V) (j : u J = J)
    (V : Band X) : ρ (localAction u J V) = ρ V := by
  have h (A : Band X) : ρ (A ⊓ J ⊔ V ⊓ Jᶜ) = ρ (A ⊓ J) + ρ (V ⊓ Jᶜ) := by
    have b : Disjoint (A ⊓ J) (V ⊓ Jᶜ) :=
      isCompl_compl.disjoint.mono inf_le_right inf_le_right
    rw [ρ.modular,b.eq_bot,ρ.map_bot,add_zero]
  have t : ρ (u V ⊓ J) = ρ (V ⊓ J) := by
    simpa only [map_inf,j] using e (V ⊓ J)
  rw [localAction,h,t,← h,← inf_sup_left,sup_compl_eq_top,inf_top_eq]

theorem local_cut (turn : u E = Eᶜ) (q : Q ≤ E) :
    E ⊓ localAction u (Q ⊔ u Q) Eᶜ = Q := by
  have s := u.asSigma.monotone q
  change u Q ≤ u E at s
  rw [turn] at s
  rw [localAction,map_neg,turn,compl_compl,inf_sup_left,← inf_assoc,← inf_assoc,
    inf_compl_eq_bot,bot_inf_eq,sup_bot_eq,inf_idem,inf_sup_left,inf_eq_right.mpr q,
    (le_compl_iff_disjoint_left.mp s).eq_bot,sup_bot_eq]

/-- If even one band is unmarked, localizing a symmetry exchanging
two marked halves can move a marked half outside the marking. -/
theorem bad_switch {ρ : SigmaValuation (Band X)} (k : Function.Involutive u)
    (e : ∀ V, ρ (u V) = ρ V) (m : E ∈ marks X) (turn : u E = Eᶜ)
    (bad : ∃ V : Band X, V ∉ marks X) :
    ∃ T : Band X ≃o Band X, Function.Involutive T ∧ (∀ V, ρ (T V) = ρ V) ∧
      T E ∉ marks X := by
  have step {A Q : Band X} (g : A ∈ marks X) (v : u A = Aᶜ) (w : Q ≤ A)
      (b : Q ∉ marks X) :
      ∃ T : Band X ≃o Band X, Function.Involutive T ∧ (∀ V, ρ (T V) = ρ V) ∧
        T Aᶜ ∉ marks X := by
    have j : u (Q ⊔ u Q) = Q ⊔ u Q := by rw [SupHomClass.map_sup,k,sup_comm]
    refine ⟨localIso k j,local_twice k j,local_mass e j,fun h => b ?_⟩
    rw [← local_cut v w]
    exact marks_inf g h
  obtain ⟨V,b⟩ := bad
  by_cases h : V ⊓ E ∈ marks X
  · have r : V ⊓ Eᶜ ∉ marks X := fun l => b (by
      simpa only [← inf_sup_left,sup_compl_eq_top,inf_top_eq] using marks_sup h l)
    have f : u Eᶜ = Eᶜᶜ := by rw [map_neg,turn]
    simpa only [compl_compl] using step (marks_compl m) f inf_le_right r
  obtain ⟨T,a,c,l⟩ := step m turn inf_le_right h
  exact ⟨T,a,c,fun d => l (by rw [map_compl']; exact marks_compl d)⟩

end Band
end SigmaValuation.FiniteLaw
end
