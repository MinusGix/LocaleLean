/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.InvariantTests

/-! # Automatic observability under an ergodic transformation

For an algebra with complemented countable joins, the largest open
where all its tests are observable is dense. Closure under taking
predecessors forces this open to be top in an ergodic system.
-/

open Order Observable SigmaValuation SigmaCompleteLattice LocaleLean.Integration SigmaSublocale
noncomputable section
namespace Order.TestAlgebra
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {S : Set (SigmaSublocale X)} (h : TestAlgebra S)
local notation "L" => SigmaSublocale X
local notation "B" => Clopen (SigmaSublocale X)

def subalgebra : BooleanSubalgebra B where
  carrier := {d | d.elt ∈ S}
  infClosed' := fun _ a _ b => h.inf a b
  supClosed' := fun _ a _ b => h.sup a b
  compl_mem' := by
    intro d m
    obtain ⟨y,k,c⟩ := h.compl _ m
    change d.compl ∈ S
    exact (c.right_unique d.isCompl') ▸ k
  bot_mem' := h.bot

theorem limits (ρ : SigmaValuation (SigmaSublocale X)) [IsFiniteValuation ρ] :
    BooleanTopology.Limits (charge ρ) h.subalgebra Set.univ := by
  apply charge_limits
  intro f m
  obtain ⟨y,t⟩ := h.countable (fun n => (f n).elt) m
  exact ⟨⟨_,y,t⟩,Set.mem_univ _,rfl⟩

variable (fit : IsFitted X) (faith : Random.IsFaithful μ)
    (basis : SigmaFrame.HasCountableBasis X)
include h fit faith basis

theorem patch {u : X} (n : u ≠ ⊥) :
    ∃ v, v ≤ u ∧ v ≠ ⊥ ∧ OnOpen (Subtype.val : S → L) v := by
  let pr := basis.principalIdeals
  let ρ := μ.outerSubValuation fit
  let : IsFiniteValuation ρ := ⟨μ.outerSub_top.trans_ne (μ.measure_ne_top _)⟩
  have z : Clopen.ofOpenSub u ≠ ⊥ := fun e => n (openSub_injective
    ((congrArg Clopen.elt e).trans openSub_bot.symm))
  obtain ⟨_,⟨v,rfl⟩,l,d,k⟩ := (openTopology pr).patch (charge_strict fit faith)
    (limits_opens ρ pr) (h.limits ρ) (topology_basis pr basis) (Set.mem_range_self _) z
  refine ⟨v,openSub_le_openSub_iff.mp l,?_,fun y => ?_⟩
  · rintro rfl
    exact d (Clopen.ext openSub_bot)
  obtain ⟨b,_,c⟩ := h.compl _ y.property
  obtain ⟨a,e⟩ := k (⟨_,b,c⟩ : B) y.property
  exact ⟨a,congrArg Clopen.elt e⟩

omit h fit faith basis in
theorem observable_of_patch (pr : SigmaFrame.HasPrincipalIdeals X)
    (patch : (⊤ : X) ≠ ⊥ → ∃ v : X, v ≤ ⊤ ∧ v ≠ ⊥ ∧ OnOpen (Subtype.val : S → L) v)
    {f : X →σ X} (erg : OpenErgodic f) (p : HasPredecessors (pullback f) S) :
    S ⊆ Set.range openSub := by
  obtain ⟨v,a,t⟩ := greatest_domain pr (Subtype.val : S → L)
  have r : OnOpen (Subtype.val : S → L) (f v) := by
    intro y
    obtain ⟨b,k,e⟩ := p _ y.property
    obtain ⟨u,j⟩ := a ⟨b,k⟩
    exact ⟨f u,by rw [← pullback_openSub,j,(coframe_pullback f).map_inf,pullback_openSub,e]⟩
  have eq : v = ⊤ := by
    by_cases z : (⊤ : X) = ⊥
    · exact top_unique (z.le.trans bot_le)
    obtain ⟨w,_,n,m⟩ := patch z
    exact erg v (t _ r) (fun l => n (bot_unique ((t w m).trans_eq l)))
  intro x m
  simpa only [eq,openSub_top,top_inf_eq] using a ⟨x,m⟩

theorem observable {f : X →σ X} (erg : OpenErgodic f) (p : HasPredecessors (pullback f) S) :
    S ⊆ Set.range openSub :=
  observable_of_patch basis.principalIdeals (h.patch fit faith basis) erg p

end Order.TestAlgebra
end
