/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IdealProbes

/-! # Recovering a σ-frame from the addition table of all its valuations

The laws which absorb a given law determine all its zeros. The
idempotents are the laws taking values zero and infinity. Even their
addition table alone suffices to reconstruct the σ-frame.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section


namespace NullMixtures
variable {D : Type*}

/-- Expressed entirely in terms of the addition of laws. -/
def sameAbsorbers (add : D → D → D) (p q : D) :=
  ∀ r, add r p = r ↔ add r q = r

end NullMixtures

namespace SigmaValuation
section
variable {L : Type*} [SigmaCompleteLattice L] {p q : SigmaValuation L}

theorem absorbs_iff : p.plus q = p ↔ ∀ x, p x ≠ ∞ → q x = 0 := by
  rw [SigmaValuation.ext_iff]
  simp only [plus_apply]
  refine ⟨fun k x m => (ENNReal.add_right_inj m).mp ((k x).trans (add_zero _).symm),?_⟩
  intro k x
  by_cases e : p x = ∞
  · simp [e]
  rw [k x e,add_zero]

theorem idempotent_iff : p.plus p = p ↔ p.ZeroInfinity := by
  rw [absorbs_iff]
  exact ⟨fun k x => or_iff_not_imp_right.mpr (k x),fun k x => (k x).resolve_right⟩

def Binary (L : Type*) [SigmaCompleteLattice L] := {p : SigmaValuation L // p.plus p = p}

namespace Binary

def plus (a b : Binary L) : Binary L :=
  ⟨a.val.plus b.val,idempotent_iff.mpr (by
    intro x
    rw [plus_apply]
    rcases idempotent_iff.mp a.property x with e|e
    · rw [e,zero_add]
      exact idempotent_iff.mp b.property x
    simp [e])⟩

theorem absorption (a b : Binary L) :
    a.plus b = a ↔ ∀ x, a.val x = 0 → b.val x = 0 := by
  rw [show a.plus b = a ↔ a.val.plus b.val = a.val from
    ⟨fun e => congrArg (fun a : Binary L => a.val) e,fun e => Subtype.ext e⟩,absorbs_iff]
  exact ⟨fun h x k => h x (k.trans_ne ENNReal.zero_ne_top),
    fun h x k => h x ((idempotent_iff.mp a.property x).resolve_right k)⟩

end Binary

end
variable {X : Type*} [SigmaFrame X] {p q : SigmaValuation X}

theorem binaryPatterns (X : Type*) [SigmaFrame X] :
    Full Binary.plus Eq (fun r : Binary X => r.val.zeroIdeal) := by
  constructor
  · intro I
    exact ⟨⟨I.probe.onOpens,idempotent_iff.mpr fun x => I.probe_binary _⟩,I.probe_ideal⟩
  intro a b
  rw [eq_comm,Binary.absorption]
  exact ⟨fun h {x} => h x,fun h x => @h x⟩

theorem sameAbsorbers_iff : sameAbsorbers plus p q ↔ ∀ x, p x = 0 ↔ q x = 0 := by
  constructor
  · intro h x
    let I := SigmaIdeal.principal x
    have k (r : SigmaValuation X) : I.probe.onOpens.plus r = I.probe.onOpens ↔ r x = 0 := by
      rw [absorbs_iff]
      refine ⟨fun m => m _ ((I.probe_zero.mpr
        (SigmaIdeal.self_mem_principal x)).trans_ne ENNReal.zero_ne_top),?_⟩
      intro z y f
      have e : y ∈ I := I.probe_zero.mp ((I.probe_binary _).resolve_right f)
      exact r.zeroIdeal.down_closed' (SigmaIdeal.mem_principal.mp e) z
    exact (k p).symm.trans ((h I.probe.onOpens).trans (k q))
  intro h r
  simp only [absorbs_iff,h]

theorem allPatterns (X : Type*) [SigmaFrame X] :
    Full plus (sameAbsorbers plus) (zeroIdeal (X := X)) := by
  refine ⟨fun I => ⟨I.probe.onOpens,I.probe_ideal⟩,fun p q => ?_⟩
  simp only [sameAbsorbers_iff,plus_apply,add_eq_zero,iff_self_and]
  exact ⟨fun h {x} => h x,fun h x => @h x⟩

/-- No unit of mass, topology, order on laws or named tests are inputs. -/
def fromAddition (X : Type*) [SigmaFrame X] :
    X ≃o Tests (plus (L := X)) (sameAbsorbers plus) := (allPatterns X).recover

theorem fromAddition_zero (x : X) (p : SigmaValuation X) :
    p ∈ vanishes (fromAddition X x) ↔ p x = 0 := (allPatterns X).read x p

end SigmaValuation
end
