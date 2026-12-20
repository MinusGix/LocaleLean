/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullReconstruction
import LocaleLean.SigmaSublocale.DisjointSum
import LocaleLean.SigmaSublocale.IdealProduct

/-! # Equal mixtures on binary disjoint sums

All regions, all null pieces, all bounded-join ideals and the trace
map split into the corresponding binary products.
-/

namespace SumOpens
open SigmaSublocale SigmaValuation Order BoundedJoinIdeal SigmaCompleteLattice
open scoped ENNReal
noncomputable section
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  (μ : SigmaValuation X) (ν : SigmaValuation Y)

/-- Toss a fair coin, then use the corresponding law. -/
def mix : SigmaValuation (SumOpens X Y) where
  toFun a := (μ a.1 + ν a.2) / 2
  map_bot' := by
    change (μ ⊥ + ν ⊥) / 2 = 0
    simp
  monotone' _ _ le := ENNReal.div_le_div_right (add_le_add (μ.mono le.1) (ν.mono le.2)) _
  modular' a b := by
    rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same, add_add_add_comm,
      μ.modular,ν.modular,add_add_add_comm]
    rfl
  σcontinuous' f hf := by
    have p : Monotone (fun i => (f i).1) := fun _ _ h => (hf h).1
    have q : Monotone (fun i => (f i).2) := fun _ _ h => (hf h).2
    change (μ (σSup fun i => (f i).1) + ν (σSup fun i => (f i).2)) / 2 = _
    rw [μ.σcontinuous p,ν.σcontinuous q, ENNReal.iSup_add_iSup_of_monotone
      (f := fun i => μ (f i).1) (g := fun i => ν (f i).2)
      (μ.mono.comp p) (ν.mono.comp q), ENNReal.iSup_div]

theorem mix_apply (a : X) (b : Y) : mix μ ν (a,b) = (μ a + ν b) / 2 := rfl

instance [IsProbabilityValuation μ] [IsProbabilityValuation ν] :
    IsProbabilityValuation (mix μ ν) := by
  constructor
  change (μ ⊤ + ν ⊤) / 2 = 1
  rw [IsProbabilityValuation.measure_top,IsProbabilityValuation.measure_top,one_add_one_eq_two]
  exact ENNReal.div_self (by simp) (by simp)

/-- Outer masses split too, with no assumption of fittedness. -/
theorem outer_pair (A : SigmaSublocale X) (B : SigmaSublocale Y) :
    (mix μ ν).outerSub (pair A B) = (μ.outerSub A + ν.outerSub B) / 2 := by
  apply le_antisymm
  · apply (ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))).mpr
    unfold outerSub outerFilter
    simp_rw [ENNReal.iInf_add,ENNReal.add_iInf]
    refine _root_.le_iInf₂ fun a ha => _root_.le_iInf₂ fun b hb => ?_
    apply (ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))).mp
    exact (mix μ ν).outerSub_le_of_le (U := (a,b))
      (by rw [← pair_open]; exact pair_le_pair.mpr ⟨ha,hb⟩)
  refine _root_.le_iInf₂ fun p hp => ?_
  have le : pair A B ≤ openSub p := hp
  obtain ⟨a,b⟩ := p
  rw [← pair_open a b, pair_le_pair] at le
  exact ENNReal.div_le_div_right
    (add_le_add (μ.outerSub_le_of_le le.1) (ν.outerSub_le_of_le le.2)) _

theorem pair_null (A : SigmaSublocale X) (B : SigmaSublocale Y) :
    pair A B ∈ (mix μ ν).nullPieces ↔ A ∈ μ.nullPieces ∧ B ∈ ν.nullPieces := by
  change (mix μ ν).outerSub (pair A B) = 0 ↔ μ.outerSub A = 0 ∧ ν.outerSub B = 0
  simp [outer_pair, ENNReal.div_eq_zero_iff]

def pieces : ↥μ.nullPieces × ↥ν.nullPieces ≃o ↥(mix μ ν).nullPieces := by
  let f (p : ↥μ.nullPieces × ↥ν.nullPieces) : ↥(mix μ ν).nullPieces :=
    ⟨pair p.1.val p.2.val,(pair_null μ ν _ _).mpr ⟨p.1.property,p.2.property⟩⟩
  refine OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f (fun _ _ => pair_le_pair)) ?_
  intro A
  have h := (pair_null μ ν _ _).mp (show pair (left A.val) (right A.val) ∈
    (mix μ ν).nullPieces by rw [pair_components]; exact A.property)
  exact ⟨(⟨_,h.1⟩,⟨_,h.2⟩),Subtype.ext (pair_components _)⟩

local instance pieceBot : OrderBot ↥μ.nullPieces where
  bot := ⟨⊥,μ.outerSub_bot⟩
  bot_le _ := bot_le (α := SigmaSublocale X)

/-- Ideal splitting is induced by the null order isomorphism. -/
def ideals : BoundedJoinIdeal μ.nullPieces × BoundedJoinIdeal ν.nullPieces ≃o
    BoundedJoinIdeal (mix μ ν).nullPieces :=
  prodIso.trans (BoundedJoinIdeal.congr (pieces μ ν))

theorem ideals_trace (A : SigmaSublocale X) (B : SigmaSublocale Y) :
    ideals μ ν (trace μ.nullPieces_lower A,trace ν.nullPieces_lower B) =
      trace (mix μ ν).nullPieces_lower (pair A B) := by
  apply Subtype.ext
  ext p
  obtain ⟨x,rfl⟩ := (pieces μ ν).surjective p
  let I := rectangle (trace μ.nullPieces_lower A) (trace ν.nullPieces_lower B)
  change (pieces μ ν).symm (pieces μ ν x) ∈ I.val ↔ pair x.1.val x.2.val ≤ pair A B
  rw [OrderIso.symm_apply_apply, pair_le_pair]
  rfl

theorem trace_surjective_iff :
    Function.Surjective (trace (mix μ ν).nullPieces_lower) ↔
      Function.Surjective (trace μ.nullPieces_lower) ∧
      Function.Surjective (trace ν.nullPieces_lower) := by
  constructor
  · intro h
    have step (I : BoundedJoinIdeal μ.nullPieces) (J : BoundedJoinIdeal ν.nullPieces) :
        ∃ A B, trace μ.nullPieces_lower A = I ∧ trace ν.nullPieces_lower B = J := by
      obtain ⟨Z,e⟩ := h (ideals μ ν (I,J))
      rw [← pair_components Z, ← ideals_trace,OrderIso.apply_eq_iff_eq] at e
      exact ⟨_,_,congrArg Prod.fst e,congrArg Prod.snd e⟩
    exact ⟨fun I => by obtain ⟨A,_,k,_⟩ := step I ⊥; exact ⟨A,k⟩,
      fun J => by obtain ⟨_,B,_,k⟩ := step ⊥ J; exact ⟨B,k⟩⟩
  rintro ⟨h,k⟩ I
  obtain ⟨⟨J,K⟩,rfl⟩ := (ideals μ ν).surjective I
  obtain ⟨A,rfl⟩ := h J
  obtain ⟨B,rfl⟩ := k K
  exact ⟨_,(ideals_trace μ ν A B).symm⟩

theorem trace_injective_iff :
    Function.Injective (trace (mix μ ν).nullPieces_lower) ↔
      Function.Injective (trace μ.nullPieces_lower) ∧
      Function.Injective (trace ν.nullPieces_lower) := by
  constructor
  · intro h
    have step {a c : SigmaSublocale X} {b d : SigmaSublocale Y}
        (f : trace μ.nullPieces_lower a = trace μ.nullPieces_lower c)
        (g : trace ν.nullPieces_lower b = trace ν.nullPieces_lower d) : (a,b) = (c,d) := by
      apply regions.injective
      apply h
      rw [show regions (a,b) = pair a b from rfl, show regions (c,d) = pair c d from rfl,
        ← ideals_trace, ← ideals_trace, f, g]
    exact ⟨fun _ _ eq => congrArg Prod.fst (step (b := ⊥) eq rfl),
      fun _ _ eq => congrArg Prod.snd (step (a := ⊥) rfl eq)⟩
  rintro ⟨h,k⟩ A B eq
  rw [← pair_components A, ← pair_components B, ← ideals_trace,
    ← ideals_trace, OrderIso.apply_eq_iff_eq] at eq
  rw [← pair_components A, ← pair_components B, h (congrArg Prod.fst eq),
    k (congrArg Prod.snd eq)]

theorem null_cover_iff :
    SupSet.sSup (mix μ ν).nullPieces = ⊤ ↔
      SupSet.sSup μ.nullPieces = ⊤ ∧ SupSet.sSup ν.nullPieces = ⊤ := by
  have eq : SupSet.sSup (mix μ ν).nullPieces =
      pair (SupSet.sSup μ.nullPieces) (SupSet.sSup ν.nullPieces) := by
    refine le_antisymm (_root_.sSup_le ?_) ?_
    · intro Z hz
      rw [← pair_components Z] at hz ⊢
      obtain ⟨a,b⟩ := (pair_null μ ν _ _).mp hz
      exact pair_le_pair.mpr ⟨_root_.le_sSup a,_root_.le_sSup b⟩
    let Z := SupSet.sSup (mix μ ν).nullPieces
    change _ ≤ Z
    rw [← pair_components Z,pair_le_pair]
    have le (A : SigmaSublocale X) (B : SigmaSublocale Y)
        (ha : A ∈ μ.nullPieces) (hb : B ∈ ν.nullPieces) : A ≤ left Z ∧ B ≤ right Z := by
      apply pair_le_pair.mp
      rw [pair_components]
      exact _root_.le_sSup ((pair_null μ ν A B).mpr ⟨ha,hb⟩)
    exact ⟨_root_.sSup_le fun _ h => (le _ _ h ν.outerSub_bot).1,
      _root_.sSup_le fun _ h => (le _ _ μ.outerSub_bot h).2⟩
  rw [eq, ← (regions (X := X) (Y := Y)).map_top]
  change regions (_,_) = regions ((⊤ : SigmaSublocale X),(⊤ : SigmaSublocale Y)) ↔ _
  rw [OrderIso.apply_eq_iff_eq,Prod.mk.injEq]

end
end SumOpens
