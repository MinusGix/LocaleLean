/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoinSystem
import LocaleLean.Integration.ShiftRecognition

/-! # An order test for a measured transition

Use just the abstract order of the exact exceptions with its named
shift. No open or numerical labels are required. The allowed maps
form precisely the action of the measured observable endomorphisms.
-/

open SigmaValuation
namespace Order
variable {P : Type*} [PartialOrder P]

def MeasuredArrow (s : P ≃o P) (t : P → P) :=
  TestAction t ∧
  Set.MapsTo (ExactCompletion.extend t) (InvariantOpens (ExactCompletion.congr s))
    (InvariantOpens (ExactCompletion.congr s)) ∧
  ∀ ρ : SigmaValuation (ExactCompletion P), ρ ⊤ = 1 →
    (∀ y, ρ (ExactCompletion.congr s y) = ρ y) → ∀ y, ρ (ExactCompletion.extend t y) = ρ y

end Order

open Order SigmaSublocale SigmaValuation SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace
open NullPieces NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
namespace CoinSystem
open NullPieces.Coordinates
local notation "W" => ExactCompletion Exact
variable {t v : Exact → Exact} {f g : X →σ X}

structure Acts (t : Exact → Exact) (f : X →σ X) : Prop where
  price : ∀ x, (μ) (f x) = (μ) x
  rule : ∀ p, pullback f p.val.val = (t p).val.val

theorem Acts.unique (h : Acts t f) (k : Acts t g) : f = g :=
  pullback_injective ((coframe_pullback f).ext_exact random_fitted cheapCovers random_basis
    (coframe_pullback g) (fun p => (h.rule p).trans (k.rule p).symm))

theorem Acts.action_unique (h : Acts t f) (k : Acts v f) : t = v :=
  funext fun p => (μ).exactEmbedding.injective ((h.rule p).symm.trans (k.rule p))

theorem acts_id : Acts id SigmaFrameHom.id := by
  have e : pullback (SigmaFrameHom.id : X →σ X) = id :=
    Observable.coframe_ext (coframe_pullback _) (IsCoframeMap.of_iso (OrderIso.refl _))
      (pullback_openSub _)
  exact ⟨fun _ => rfl,fun p => congrFun e p.val.val⟩

theorem Acts.comp (a : Acts t f) (b : Acts v g) : Acts (v ∘ t) (g.comp f) := by
  refine ⟨fun x => (b.price _).trans (a.price x),fun p => ?_⟩
  rw [pullback_comp,a.rule,b.rule]
  rfl

theorem Acts.allowed (a : Acts t f) : MeasuredArrow step t := by
  have d := fromExact_extend (coframe_pullback f) a.rule
  rw [MeasuredArrow,step_opens]
  refine ⟨(exact_action_iff t).mpr ⟨_,⟨coframe_pullback f,a.rule⟩,fun _ k =>
    k.1.ext_exact random_fitted cheapCovers random_basis (coframe_pullback f)
      (fun p => (k.2 p).trans (a.rule p).symm)⟩,?_,?_⟩
  · rintro y ⟨u,rfl⟩
    exact ⟨f u,(congrArg fromExact (pullback_openSub f u).symm).trans (d _)⟩
  intro ρ e k y
  obtain ⟨A,rfl⟩ := fromExact.surjective y
  have r := (exact_price ρ).mp ⟨e,k⟩
  rw [← d,r,r,Conditioning.outer_pullback random_fitted random_fitted f a.price A]

theorem allowed_iff (t : Exact → Exact) : MeasuredArrow step t ↔ ∃! f, Acts t f := by
  refine ⟨?_,fun ⟨_,h,_⟩ => h.allowed⟩
  rw [MeasuredArrow,step_opens]
  rintro ⟨h,k,l⟩
  obtain ⟨F,⟨m,r⟩,_⟩ := (exact_action_iff t).mp h
  have d := fromExact_extend m r
  have p (u : X) : F (openSub u) ∈ Set.range openSub := by
    obtain ⟨x,e⟩ := k (Set.mem_range_self u)
    exact ⟨x,fromExact.injective (e.trans (d _).symm)⟩
  obtain ⟨f,rfl,_⟩ := (pullback_iff_opens m).mpr p
  obtain ⟨ρ,⟨e,a⟩,_⟩ := exact_price_unique
  have z := (exact_price ρ).mp ⟨e,a⟩
  have w (x) : (μ) (f x) = (μ) x := by
    have q := l ρ e a (fromExact (openSub x))
    rwa [← d,pullback_openSub,z,z,(μ).outerSub_openSub,(μ).outerSub_openSub] at q
  exact ⟨f,⟨w,r⟩,fun _ u => u.unique ⟨w,r⟩⟩

end CoinSystem
end CantorSpace
end
