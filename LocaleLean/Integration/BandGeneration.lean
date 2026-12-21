/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandMorphisms
import LocaleLean.Integration.MeasuredFit

/-! # Observations generate the band algebra as a complete Boolean algebra

One needs only complementation and arbitrary joins. After a complete
map into a Boolean algebra carrying a faithful finite measure, countable
joins suffice. The source σ-frame is arbitrary.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open SigmaSublocale (Constructible openSub closedSub)
namespace Band

theorem generate_complete (P : Band X → Prop)
    (obs : ∀ x, P (observations X x)) (neg : ∀ U, P U → P Uᶜ)
    (joins : ∀ S : Set (Band X), (∀ U ∈ S, P U) → P (sSup S)) (U : Band X) : P U := by
  have meets (S : Set (Band X)) (h : ∀ V ∈ S, P V) : P (sInf S) := by
    rw [← compl_compl (sInf S)]
    apply neg
    rw [compl_sInf,← sSup_image]
    exact joins _ (by rintro _ ⟨V,k,rfl⟩; exact neg _ (h V k))
  have c (A : SigmaSublocale X) (k : Constructible A) : P (ofRegion A) := by
    induction k with
    | opens x => exact obs x
    | closed x =>
      rw [(region_map.isCompl (closedSub_isCompl_openSub x)).eq_compl]
      exact neg _ (obs x)
    | @inf A B _ _ a b =>
      rw [region_inf,← sInf_pair]
      exact meets _ (by simp [a,b])
    | @sup A B _ _ a b =>
      rw [region_sup,← sSup_pair]
      exact joins _ (by simp [a,b])
  have r (A : SigmaSublocale X) : P (ofRegion A) := by
    rw [← Constructible.meet A,region_sInf]
    exact meets _ (by rintro _ ⟨B,k,rfl⟩; exact c _ k.1)
  rw [← sup_principals U]
  apply joins
  rintro _ ⟨ν,_,rfl⟩
  rw [← compl_compl (principal ν)]
  apply neg
  rw [principal_compl]
  exact joins _ (by rintro _ ⟨A,_,rfl⟩; exact r A)

theorem map_neg {D E : Type*} [CompleteBooleanAlgebra D] [CompleteBooleanAlgebra E]
    (g : CompleteLatticeHom D E) (x : D) : g xᶜ = (g x)ᶜ := by
  apply IsCompl.right_unique _ isCompl_compl
  exact IsCompl.of_eq (by rw [← map_inf,inf_compl_eq_bot,BotHomClass.map_bot])
    (by rw [← SupHomClass.map_sup,sup_compl_eq_top,TopHomClass.map_top])

theorem complete_ext {E : Type*} [CompleteBooleanAlgebra E]
    {g k : CompleteLatticeHom (Band X) E}
    (h : ∀ x, g (observations X x) = k (observations X x)) : g = k := by
  apply CompleteLatticeHom.ext
  refine generate_complete (fun U => g U = k U) h ?_ ?_
  · intro U e
    rw [map_neg,map_neg,e]
  intro S b
  rw [map_sSup,map_sSup,sSup_image,sSup_image]
  exact iSup_congr fun U => iSup_congr fun m => b U m

theorem measured_generation {E : Type*} [CompleteBooleanAlgebra E]
    {η : SigmaValuation E} [η.IsFiniteValuation] (f : Random.IsFaithful η)
    (g : CompleteLatticeHom (Band X) E) (s : Function.Surjective g)
    (P : E → Prop) (o : ∀ x, P (g (observations X x)))
    (n : ∀ A B, IsCompl A B → P A → P B)
    (j : ∀ w : ℕ → E, (∀ i, P (w i)) → P (σSup w)) (x : E) : P x := by
  obtain ⟨U,rfl⟩ := s x
  refine generate_complete (fun V => P (g V)) o ?_ ?_ U
  · intro V h
    rw [map_neg]
    exact n _ _ isCompl_compl h
  intro S k
  rw [map_sSup]
  have b : P ⊥ := by simpa only [SigmaFrameHom.map_bot,BotHomClass.map_bot] using o ⊥
  obtain ⟨w,m,l⟩ := LocaleLean.Integration.Conditioning.countable_join f (g '' S)
  have e : sSup (g '' S) = σSup w := le_antisymm (sSup_le l)
    (σSup_le _ _ fun i => (m i).elim le_sSup fun t => t.le.trans bot_le)
  rw [e]
  apply j
  intro i
  rcases m i with ⟨V,h,u⟩|u
  · exact u ▸ k V h
  exact u.symm ▸ b

end Band
end SigmaValuation.FiniteLaw
end
