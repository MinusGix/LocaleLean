/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BooleanExceptions
import LocaleLean.Integration.BooleanBarrier
import LocaleLean.Integration.ConditioningFitted

/-! # The logic on the join of nulls from just the Boolean nulls

One auxiliary faithful valuation gives the countable selection.
The valuation defining nullity is arbitrary. When its zeros do
not cover the whole locale, the answer is the quotient logic.
-/

open Order SigmaSublocale SigmaCompleteLattice LocaleLean.Integration
noncomputable section

namespace SigmaFrame.HasPrincipalIdeals
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]

theorem image (p : SigmaFrame.HasPrincipalIdeals X) (b : X →σ Y)
    (o : Function.Surjective b) : SigmaFrame.HasPrincipalIdeals Y := by
  intro I
  let J : SigmaIdeal X :=
    { carrier := b ⁻¹' (I : Set Y)
      down_closed := fun _ _ l => I.down_closed (b.monotone l)
      bot_mem := by change b ⊥ ∈ I; rw [b.map_bot]; exact I.bot_mem
      σSup_mem := fun z h => by
        change b (σSup z) ∈ I
        rw [b.map_σSup]
        exact I.σSup_mem _ h }
  obtain ⟨u,m,h⟩ := p J
  refine ⟨b u,m,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := o y
  exact fun k => b.monotone (h x k)

theorem quotient (p : SigmaFrame.HasPrincipalIdeals X) (A : SigmaSublocale X) :
    SigmaFrame.HasPrincipalIdeals A.Quotient :=
  p.image (SigmaSublocale.Quotient.mkHom A) (by
    intro x
    induction x using SigmaSublocale.Quotient.inductionOn
    exact ⟨_,rfl⟩)

end SigmaFrame.HasPrincipalIdeals

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X] {A Z : SigmaSublocale X}

theorem IsBoolean.pushforward (h : IsBoolean Z) (l : Z ≤ A) : IsBoolean (pushforward l) := by
  intro x
  induction x using SigmaSublocale.Quotient.inductionOn
  rename_i u
  obtain ⟨v,b,c⟩ := h u
  refine ⟨Quotient.mk A v,?_,?_⟩
  · rw [Quotient.mk_inf,← Quotient.mk_bot,pushforward_rel]
    exact b
  rw [Quotient.mk_sup,← Quotient.mk_top,pushforward_rel]
  exact c

namespace BooleanOrder
variable {P : Type*} [PartialOrder P]
  (p : SigmaFrame.HasPrincipalIdeals X) (f : IsFitted X) (e : BooleanOrder X ≃o P)

def onOrder : X ≃o ClosureOpens (Set.univ : Set P) := by
  let t (u : X) : ClosureOpens (Set.univ : Set P) :=
    OrderDual.toDual ⟨_,e (piece p u),Set.mem_univ _,rfl⟩
  have r (u v : X) : t u ≤ t v ↔ u ≤ v := by
    change closureProfile (e (piece p v)) ⊆ closureProfile (e (piece p u)) ↔ _
    rw [← e.surjective.preimage_subset_preimage_iff]
    have z (w : X) : e ⁻¹' closureProfile (e (piece p w)) = closureProfile (piece p w) :=
      Set.ext fun a => ClosureBelow.map_iff e a _
    rw [z,z]
    exact (logic p f).le_iff_le
  apply OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff t r)
  intro y
  obtain ⟨a,_,z⟩ := (OrderDual.ofDual y).property
  obtain ⟨b,rfl⟩ := e.surjective a
  obtain ⟨u,rfl⟩ := piece_onto p b
  exact ⟨u,Subtype.ext z⟩

theorem onOrder_mem (u : X) (a : BooleanOrder X) :
    e a ∈ (OrderDual.ofDual (onOrder p f e u)).val ↔ a.val ≤ closedSub u :=
  (ClosureBelow.map_iff e _ _).trans (hull p f _ _)

end BooleanOrder
end SigmaSublocale

namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] {η : SigmaValuation X} (μ : SigmaValuation X)
  (h : Random.IsFaithful η) (i : IsFitted X)
local notation "J" => SupSet.sSup μ.nullPieces

def booleanPieces : Set μ.nullPieces := {z | IsBoolean z.val}

include h in
theorem boolean_below (A : BooleanOrder X) :
    μ.outerSub A.val = 0 ↔ A.val ≤ J := by
  refine ⟨fun z => _root_.le_sSup (show A.val ∈ μ.nullPieces from z),fun l => ?_⟩
  obtain ⟨T,u,c,k⟩ := boolean_countable h A μ.nullPieces l
  exact μ.nullPieces_lower k (μ.nullPieces_closed T u c)

def booleanBelow : BooleanOrder (J).Quotient ≃o ↥μ.booleanPieces where
  toFun a := ⟨⟨_,(boolean_below μ h ⟨_,a.property.comap⟩).mpr (comap_le _ _)⟩,a.property.comap⟩
  invFun a := ⟨_,IsBoolean.pushforward a.property
    (_root_.le_sSup (show a.val.val ∈ μ.nullPieces from a.val.property))⟩
  left_inv a := Subtype.ext (pushforward_comap _ a.val)
  right_inv a := Subtype.ext (Subtype.ext (comap_pushforward
    (_root_.le_sSup (show a.val.val ∈ μ.nullPieces from a.val.property))))
  map_rel_iff' := comap_le_comap_iff _ _ _

def logicOnNullJoin : (J).Quotient ≃o ClosureOpens (Set.univ : Set μ.booleanPieces) :=
  BooleanOrder.onOrder (h.principalIdeals.quotient _) (Conditioning.fitted_quotient i _)
    (booleanBelow μ h)

theorem logicOnNullJoin_mem (u : X) (a : μ.booleanPieces) :
    a ∈ (OrderDual.ofDual (logicOnNullJoin μ h i (SigmaSublocale.Quotient.mk J u))).val ↔
      a.val.val ≤ closedSub u := by
  obtain ⟨z,rfl⟩ := (booleanBelow μ h).surjective a
  rw [logicOnNullJoin,BooleanOrder.onOrder_mem,← comap_le_comap_iff J,
    comap_closedSub_mk,le_inf_iff]
  simp only [comap_le,true_and]
  rfl

end SigmaValuation
end
