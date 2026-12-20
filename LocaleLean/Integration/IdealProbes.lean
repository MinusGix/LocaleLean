/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LindelofIdeals
import LocaleLean.Integration.ProbabilityLogic
import LocaleLean.Integration.OpenAgreement

/-! # All zero patterns of opens, with no assumptions on the σ-frame

A binary region valuation realizes each σ-ideal of opens. Anonymous
laws with that range of zero patterns recover the σ-ideal frame by
mixing. Its Lindelöf elements recover the original logic.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section


namespace SigmaIdeal
open Order
open SigmaSublocale (openSub openSub_le_openSub_iff)
variable {X : Type*} [SigmaFrame X] (I : SigmaIdeal X)

/-- The least countably closed lower set of regions realizing this pattern. -/
def regionZeros := countableHull (openSub '' (I : Set X))

theorem open_mem {x : X} : openSub x ∈ I.regionZeros ↔ x ∈ I := by
  refine ⟨?_,fun m => subset_countableHull _ (Set.mem_image_of_mem _ m)⟩
  rintro ⟨T,s,c,t⟩
  obtain ⟨y,m,e⟩ : ∃ y ∈ I, openSub y = sSup T := by
    rcases T.eq_empty_or_nonempty with rfl|ne
    · exact ⟨⊥,I.bot_mem,by rw [SigmaSublocale.openSub_bot,sSup_empty]⟩
    obtain ⟨f,rfl⟩ := c.exists_eq_range ne
    choose y m e using fun n => s (Set.mem_range_self (f := f) n)
    refine ⟨σSup y,I.σSup_mem y m,?_⟩
    rw [SigmaSublocale.openSub_σSup,SigmaSublocale.iSup_eq_sSup,
      show openSub ∘ y = f from funext e]
    rfl
  exact I.down_closed' (openSub_le_openSub_iff.mp (t.trans_eq e.symm)) m

def probe : SigmaValuation (SigmaSublocale X) :=
  ofZeros (countableHull_lower (openSub '' (I : Set X))) (countableHull_closed _)

theorem probe_binary : I.probe.ZeroInfinity := ofZeros_binary _ _

@[simp] theorem probe_zero {x : X} : I.probe (openSub x) = 0 ↔ x ∈ I :=
  (ofZeros_iff _ _).trans I.open_mem

theorem probe_ideal : I.probe.onOpens.zeroIdeal = I := by
  exact le_antisymm (fun {_} => I.probe_zero.mp) (fun {_} => I.probe_zero.mpr)

end SigmaIdeal

namespace NullMixtures
variable {D X : Type*} [SigmaFrame X]
variable {mix : D → D → D} {R : D → D → Prop} {I : D → SigmaIdeal X}

/-- The zero law is included, so every cone is nonempty. -/
abbrev Cones (mix : D → D → D) (R : D → D → Prop) :=
  OrderDual ↥(Set.range (cone mix R))

abbrev Tests (mix : D → D → D) (R : D → D → Prop) :=
  {C : Cones mix R // Order.CountableWitness C}

def vanishes (C : Tests mix R) : Set D := (OrderDual.ofDual C.val).val

structure Full (mix : D → D → D) (R : D → D → Prop) (I : D → SigmaIdeal X) : Prop where
  onto : Function.Surjective I
  test : ∀ p q, R p (mix p q) ↔ I p ≤ I q

namespace Full
variable (h : Full mix R I)

private theorem mem_range (h : Full mix R I) (J : SigmaIdeal X) :
    {q | J ≤ I q} ∈ Set.range (cone mix R) := by
  obtain ⟨p,rfl⟩ := h.onto J
  exact ⟨p,Set.ext (h.test p)⟩

def ideals (h : Full mix R I) : SigmaIdeal X ≃o Cones mix R :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun J : SigmaIdeal X => OrderDual.toDual
      (⟨_,h.mem_range J⟩ : ↥(Set.range (cone mix R)))) (by
        intro J K
        change ({q | K ≤ I q} ⊆ {q | J ≤ I q}) ↔ J ≤ K
        obtain ⟨p,rfl⟩ := h.onto K
        exact ⟨fun s => @s p (le_refl (I p)),fun l q k => l.trans k⟩))
    (by
      intro C
      obtain ⟨p,e⟩ := (OrderDual.ofDual C).property
      exact ⟨I p,congrArg OrderDual.toDual (Subtype.ext ((Set.ext (h.test p)).symm.trans e))⟩)

def recover (h : Full mix R I) : X ≃o Tests mix R := SigmaIdeal.recover h.ideals

theorem read (h : Full mix R I) (x : X) (p : D) :
    p ∈ vanishes (h.recover x) ↔ x ∈ I p := SigmaIdeal.principal_le_iff

end Full
end NullMixtures

namespace SigmaValuation
open SigmaSublocale (openSub)
variable {X : Type*} [SigmaFrame X]

def sameOpens (p q : SigmaValuation (SigmaSublocale X)) :=
  ∀ x, p (openSub x) = 0 ↔ q (openSub x) = 0

theorem allRegions (X : Type*) [SigmaFrame X] :
    Full plus sameOpens (fun p : SigmaValuation (SigmaSublocale X) => p.onOpens.zeroIdeal) := by
  refine ⟨fun I => ⟨I.probe,I.probe_ideal⟩,fun p q => ?_⟩
  simp only [sameOpens,plus_apply,add_eq_zero,iff_self_and]
  exact ⟨fun k {x} => k x,fun k x => @k x⟩

end SigmaValuation
end
