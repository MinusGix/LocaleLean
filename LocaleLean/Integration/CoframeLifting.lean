/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SublawLifting
import LocaleLean.Integration.SaturatedFaces

/-! # Lifting all decompositions along a coframe map

Continuous finite valuations on the full congruence frame allow the
sublaw lifting theorem to apply even if the map moves the observation
logic. In particular every fair split of the image of a probability
comes from a fair split of that very probability.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
variable {F : SigmaSublocale Y → SigmaSublocale X} (h : Order.IsCoframeMap F)
  {μ : FiniteLaw X} {ν ρ : FiniteLaw Y}

theorem transport_sub (l : ν ≤ μ.transport h) :
    ∃ τ : FiniteLaw X, τ ≤ μ ∧ τ.transport h = ν := by
  have m : ν.congruenceLaw ≤ μ.congruenceLaw.pushAlong (congruenceMap h) := by
    have k := congruence_mono l
    rw [transport,congruence_unique _ (μ.via_continuous h)] at k
    have e : μ.congruenceLaw.pushAlong (congruenceMap h) = μ.viaCongruences h :=
      ext (μ.congruenceLaw.pushAlong_apply _)
    exact k.trans e.ge
  obtain ⟨σ,k,e⟩ := lift_sublaw _ m
  refine ⟨σ.onClosed,(onClosed_mono k).trans (onClosed_congruence μ).le,?_⟩
  apply ext
  intro y
  let a := OrderDual.toDual (SigmaSublocale.closedSub y)
  have t := (σ.pushAlong_apply (congruenceMap h) a).symm.trans
    ((congrArg (fun γ : FiniteLaw (SigmaSublocale Y)ᵒᵈ => γ a) e).trans (ν.congruence_closed y))
  exact (σ.congruence_complemented (A := F (SigmaSublocale.closedSub y))
    ⟨_,h.isCompl (closedSub_isCompl_openSub y)⟩).trans t

theorem transport_split (e : μ.transport h = ν + ρ) :
    ∃ τ σ : FiniteLaw X, μ = τ + σ ∧ τ.transport h = ν ∧ σ.transport h = ρ := by
  obtain ⟨τ,k,l⟩ := transport_sub h ((le_sum ν ρ).trans e.ge)
  obtain ⟨σ,rfl⟩ := le_iff_exists.mp k
  rw [transport_add,l,add_comm,add_comm ν] at e
  exact ⟨τ,σ,rfl,l,cancel e⟩

end SigmaValuation.FiniteLaw
end

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace NullMixtures
variable {D E : Type*} {m : D → D → D} {n : E → E → E} {F : D → E}

/-- Any specified splitting of an image can be lifted with the
specified parent unchanged. -/
def Lifts (m : D → D → D) (n : E → E → E) (F : D → E) :=
  ∀ p a b, F p = n a b → ∃ q r, p = m q r ∧ F q = a ∧ F r = b

theorem Lifts.reflects (h : Lifts m n F) (W : Set E) (p : D)
    (a : HasComponent n W (F p)) : HasComponent m (F ⁻¹' W) p := by
  suffices ∀ y, HasComponent n W y → ∀ q, F q = y → HasComponent m (F ⁻¹' W) q from
    this _ a p rfl
  intro y e
  induction e with
  | here w =>
    intro q k
    exact .here (show F q ∈ W by rwa [k])
  | left _ ih =>
    intro q k
    obtain ⟨u,v,rfl,l,_⟩ := h _ _ _ k
    exact .left (ih u l)
  | right _ ih =>
    intro q k
    obtain ⟨u,v,rfl,_,l⟩ := h _ _ _ k
    exact .right (ih v l)

end NullMixtures

namespace ProbabilityLaw
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {F : SigmaSublocale Y → SigmaSublocale X} (h : Order.IsCoframeMap F)

def finite (p : ProbabilityLaw X) : FiniteLaw X := ⟨p.val,inferInstance⟩

def transport (h : Order.IsCoframeMap F) (p : ProbabilityLaw X) : ProbabilityLaw Y :=
  ⟨(p.finite.transport h).val,⟨(p.finite.transport_top h).trans p.top⟩⟩

theorem transport_apply (p : ProbabilityLaw X) (y : Y) :
    transport h p y = p.finite.price (F (SigmaSublocale.openSub y)) :=
  p.finite.transport_apply h y

theorem double {L : Type*} [SigmaCompleteLattice L] (p : ProbabilityLaw L) (x : L) :
    (p x + p x) * 2⁻¹ = p x := by
  rw [← mul_two,mul_assoc,ENNReal.mul_inv_cancel (by simp) (by simp),mul_one]

theorem lifts_transport : Lifts mix mix (transport h) := by
  intro p q r e
  have t : (p.finite + p.finite).transport h = q.finite + r.finite := by
    rw [FiniteLaw.transport_add]
    apply FiniteLaw.ext
    intro y
    change transport h p y + transport h p y = q y + r y
    apply (ENNReal.mul_left_inj (show (2 : ℝ≥0∞)⁻¹ ≠ 0 by simp) (by simp)).mp
    rw [double,e,mix_apply]
  obtain ⟨a,b,k,u,v⟩ := FiniteLaw.transport_split h t
  have mass (c : FiniteLaw X) (s : ProbabilityLaw Y) (d : c.transport h = s.finite) :
      c.val.IsProbabilityValuation :=
    ⟨(c.transport_top h).symm.trans ((congrArg (fun z : FiniteLaw Y => z ⊤) d).trans s.top)⟩
  refine ⟨⟨a.val,mass _ _ u⟩,⟨b.val,mass _ _ v⟩,?_,?_,?_⟩
  · apply ext
    intro x
    have d : p x + p x = a x + b x := congrArg (fun z : FiniteLaw X => z x) k
    change p x = (a x + b x) * 2⁻¹
    rw [← d,double]
  · exact ext fun y => congrArg (fun z : FiniteLaw Y => z y) u
  exact ext fun y => congrArg (fun z : FiniteLaw Y => z y) v

end ProbabilityLaw
end
