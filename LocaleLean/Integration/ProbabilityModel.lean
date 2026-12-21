/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MixtureMaps
import LocaleLean.Integration.PrincipalRemainder

/-! # Two ways of supplying probabilities

All probabilities on a σ-frame carrying a faithful finite law work.
So do all probabilities on a lattice of regions admitting a faithful
finite fitted presentation, with *any* choice of observable family.
In particular numerical agreement on such a family identifies any
finite region law uniquely, even when the family is not fitted.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

open Observable

namespace Observable.KernelFamily
variable {X : Type*} [SigmaFrame X] {S : Set (SigmaSublocale X)}
  (μ : SigmaValuation X) [μ.IsFiniteValuation] (fit : SigmaSublocale.IsFitted X)
  (faith : Random.IsFaithful μ) (h : KernelFamily S)
include h fit faith

/-- Equality of observable prices among finite region laws gives the
diagonal relation independently of the chosen presentation. -/
theorem determines_finite {ρ τ : SigmaValuation (SigmaSublocale X)}
    [ρ.IsFiniteValuation] (e : ∀ A ∈ S, ρ A = τ A) : ρ = τ := by
  let := h.logic
  let k := h.presents μ fit (OrderIso.refl _) faith
  let η : FiniteLaw S := ⟨h.law μ fit (OrderIso.refl _),
    ⟨ne_top_of_le_ne_top (μ.measure_ne_top _) (μ.outerSub_le_top _)⟩⟩
  let θ : FiniteLaw S := ⟨(ρ.reindex k.iso).onOpens,⟨ρ.measure_ne_top _⟩⟩
  have a : ((μ.outerSubValuation fit).reindex k.iso).onOpens = η.val := by
    apply SigmaValuation.ext
    intro u
    change μ.outerSub (k.iso (SigmaSublocale.openSub u)) = μ.outerSub u.val
    rw [k.iso_open]
  have b : (τ.reindex k.iso).onOpens = θ.val := by
    apply SigmaValuation.ext
    intro u
    change τ (k.iso (SigmaSublocale.openSub u)) = ρ (k.iso (SigmaSublocale.openSub u))
    rw [k.iso_open,e _ u.property]
  have f : Random.IsFaithful η.val := h.strict μ fit (OrderIso.refl _) faith
  apply SigmaValuation.ext
  intro A
  obtain ⟨B,rfl⟩ := k.iso.surjective A
  exact (FiniteLaw.determined_by_reference (θ := θ) (ρ := ρ.reindex k.iso) a f rfl B).trans
    (FiniteLaw.determined_by_reference (θ := θ) a f b B).symm

end Observable.KernelFamily

namespace ProbabilityLaw
variable {L M : Type*} [SigmaCompleteLattice L] [SigmaCompleteLattice M]
  {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {i : X → L} {j : Y → M}
  {R : ProbabilityLaw L → ProbabilityLaw L → Prop}
  {T : ProbabilityLaw M → ProbabilityLaw M → Prop}
  {F : ProbabilityLaw L → ProbabilityLaw M}

/-- The logic X is tested on probabilities carried by L. -/
structure Model (i : X → L) (R : ProbabilityLaw L → ProbabilityLaw L → Prop) : Prop where
  represents : Represents mix R (zeroSet ∘ i)
  decisive : ∀ x, Decisive (i x)
  evaluates : ∀ p : ProbabilityLaw L, ∃ q : ProbabilityLaw X, ∀ x, p (i x) = q x
  separates : ∀ p q : ProbabilityLaw L, (∀ x, p (i x) = q (i x)) → p = q
  relation : ∀ p q, R p q ↔ ∀ x, p (i x) = 0 ↔ q (i x) = 0

theorem open_model (μ : SigmaValuation X) [μ.IsFiniteValuation] (faith : Random.IsFaithful μ) :
    Model (id : X → X) Same :=
  ⟨reconstruction μ faith,decisive_open,fun p => ⟨p,fun _ => rfl⟩,fun _ _ => ext,fun _ _ => Iff.rfl⟩

theorem region_model {S : Set (SigmaSublocale X)} (μ : SigmaValuation X) [μ.IsFiniteValuation]
    (fit : SigmaSublocale.IsFitted X) (faith : Random.IsFaithful μ) (h : KernelFamily S) :
    letI := h.logic
    Model (Subtype.val : S → SigmaSublocale X) (On S) := by
  let := h.logic
  refine ⟨region_reconstruction μ fit faith h,
    fun x => decisive_complemented (h.complemented _ x.property),?_,?_,?_⟩
  · intro p
    let ρ : SigmaValuation S := {
      toFun := fun a => p a.val
      map_bot' := p.bot
      monotone' := fun _ _ l => p.val.mono l
      modular' := fun a b => p.val.modular a.val b.val
      σcontinuous' := fun f m => p.val.σcontinuous (f := fun i => (f i).val) m }
    exact ⟨⟨ρ,⟨p.top⟩⟩,fun _ => rfl⟩
  · intro p q e
    have a := h.determines_finite (ρ := p.val) (τ := q.val) μ fit faith fun x m => e ⟨x,m⟩
    exact ext (DFunLike.congr_fun a)
  exact fun _ _ => ⟨fun a x => a _ x.property,fun a x m => a ⟨x,m⟩⟩

end ProbabilityLaw
end
