/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DecisionBoundary
import LocaleLean.SigmaSublocale.CoframeMaps

/-! # Countable codes for coframe maps and quotient decisions -/

open Order SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace Order
variable {X L M : Type*} [SigmaFrame X] [Coframe L] [Coframe M]

/-- Countably many real codes can be combined in one. -/
def sequenceCode {Y : Type*} (f : Y ↪ Set ℕ) : (ℕ → Y) ↪ Set ℕ where
  toFun a := {n | n.unpair.2 ∈ f (a n.unpair.1)}
  inj' := by
    intro a b h
    funext i
    apply f.injective
    ext j
    simpa only [Set.mem_ofPred_eq,Nat.unpair_pair] using Set.ext_iff.mp h (Nat.pair i j)

/-- All decisions in a quotient by a rare region lift to regular regions.
Under the chain condition each regular region has a countable code. -/
theorem IntervalWitness.clopen_codes {A : L} (e : Set.Icc A ⊤ ≃o M)
    (b : ComplementedBasis L) (cc : ComplementedCCC L) (r : IsRare A)
    (c : Nonempty (Observable.Complemented L ↪ Set ℕ)) :
    Nonempty (Clopen M ↪ Set ℕ) := by
  obtain ⟨f⟩ := c
  let q := quotient le_top e
  have lift (a : Clopen M) : ∃ u : ℕ → Observable.Complemented L,
      q (σSup fun i => (u i).val) = a.elt := by
    obtain ⟨R,k,-,h⟩ := regular_lift e r a
    obtain ⟨d,m,-,o⟩ := cc.regular b R
    exact ⟨fun i => ⟨_,m i⟩,(congrArg q (o.trans k)).trans h⟩
  choose u h using lift
  refine ⟨⟨fun a => sequenceCode f (u a),fun {a d} t => ?_⟩⟩
  apply Clopen.elt_injective
  rw [← h a,← h d,(sequenceCode f).injective t]

open SigmaSublocale (openSub)

/-- A coframe map out of a countably based presentation is determined by
its restrictions to a countable basis of complemented observables. -/
theorem coframe_codes (b : SigmaFrame.HasCountableBasis X)
    (c : Nonempty (Clopen M ↪ Set ℕ)) :
    Nonempty ({F : SigmaSublocale X → M // IsCoframeMap F} ↪ Set ℕ) := by
  classical
  obtain ⟨B,p⟩ := b
  obtain ⟨f⟩ := c
  let code (F : {F : SigmaSublocale X → M // IsCoframeMap F}) (i : ℕ) : Clopen M :=
    ⟨_,_,F.property.isCompl (openSub_isCompl_closedSub (B i))⟩
  refine ⟨⟨fun F => sequenceCode f (code F),fun {F G} t => ?_⟩⟩
  have k := (sequenceCode f).injective t
  apply Subtype.ext
  apply Observable.coframe_ext F.property G.property
  intro x
  let d (i : ℕ) := if B i ≤ x then B i else ⊥
  have e : σSup d = x := by
    refine le_antisymm (σSup_le _ _ fun i => ?_) (p x _ fun i l => ?_)
    · unfold d
      split
      · assumption
      · exact bot_le
    · have w := le_σSup d i
      rwa [show d i = B i from ite_eq_left l] at w
  have j (i : ℕ) : F.val (openSub (d i)) = G.val (openSub (d i)) := by
    unfold d
    split
    · exact congrArg Clopen.elt (congrFun k i)
    · rw [SigmaSublocale.openSub_bot,F.property.map_bot,G.property.map_bot]
  have u := (Observable.laws_of_coframe F.property).join ⊤ d
  have v := (Observable.laws_of_coframe G.property).join ⊤ d
  simp only [Function.comp_apply,e,top_inf_eq,j] at u v
  exact u.trans v.symm

end Order
end
