/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.LocalCompactness
import LocaleLean.Integration.RelativePromotion
import LocaleLean.SigmaSublocale.Generated

/-! # The σ-sublocale carried by an event

Identify two old reports when they agree on the event. This gives
a literal σ-sublocale even when the event has no old interior.
Increasing covers of the quotient can be lifted to increasing families
of representatives by taking successive finite joins.
-/

namespace LocaleLean.Integration
open SigmaCompleteLattice SigmaValuation
open SigmaSublocale (IsFitted kernel openSub closedSub)
noncomputable section
universe u v

namespace Conditioning
variable {X : Type u} {B : Type v} [SigmaFrame X] [SigmaFrame B]

def carrier (b : X →σ B) (D : B) : SigmaSublocale X :=
  kernel ((SigmaSublocale.Quotient.mkHom (openSub D)).comp b)

namespace carrier
variable {b : X →σ B} {D E : B} {U V : X}

theorem rel_iff : (carrier b D).rel U V ↔ b U ⊓ D = b V ⊓ D :=
  SigmaSublocale.Quotient.mk_eq_mk

def trace (b : X →σ B) (D : B) : X →σ (carrier b D).Quotient :=
  SigmaSublocale.Quotient.mkHom _

theorem onto (b : X →σ B) (D : B) : Function.Surjective (trace b D) :=
  fun W => Quot.exists_rep W

theorem trace_le_iff : trace b D U ≤ trace b D V ↔ b U ⊓ D ≤ b V := by
  change SigmaSublocale.Quotient.mk _ U ≤ SigmaSublocale.Quotient.mk _ V ↔ _
  rw [SigmaSublocale.Quotient.mk_le_mk, rel_iff, b.map_inf, inf_right_comm, inf_eq_left]

theorem trace_top_iff : trace b D U = ⊤ ↔ D ≤ b U := by
  rw [← top_le_iff]
  conv_lhs => lhs; rw [← (trace b D).map_top]
  rw [trace_le_iff, b.map_top, top_inf_eq]

theorem mono (le : D ≤ E) : carrier b D ≤ carrier b E := by
  intro U V h
  apply rel_iff.mpr
  rw [← inf_eq_right.mpr le, ← inf_assoc, rel_iff.mp h, inf_assoc]

theorem sup (b : X →σ B) (D E : B) :
    carrier b (D ⊔ E) = carrier b D ⊔ carrier b E := by
  apply le_antisymm _ (sup_le (mono le_sup_left) (mono le_sup_right))
  intro U V h
  rw [SigmaSublocale.sup_rel, rel_iff, rel_iff] at h
  rw [rel_iff, inf_sup_left, inf_sup_left, h.1, h.2]

theorem bot (b : X →σ B) : carrier b ⊥ = ⊥ := by
  apply bot_unique
  intro U V _
  simp only [rel_iff, inf_bot_eq]

theorem le_open_iff : carrier b D ≤ openSub U ↔ D ≤ b U := by
  constructor
  · intro h
    have hi := rel_iff.mp (h ⊤ U (show ⊤ ⊓ U = U ⊓ U by simp))
    rw [b.map_top, top_inf_eq] at hi
    exact hi.le.trans inf_le_left
  intro le V W h
  change V ⊓ U = W ⊓ U at h
  rw [rel_iff, ← inf_eq_right.mpr le, ← inf_assoc, ← b.map_inf, h, b.map_inf, inf_assoc]

theorem le_closed_iff : carrier b D ≤ closedSub U ↔ Disjoint D (b U) := by
  constructor
  · intro h
    have hi := rel_iff.mp (h U ⊥ (show U ⊔ U = ⊥ ⊔ U by simp))
    rw [b.map_bot, bot_inf_eq] at hi
    exact (disjoint_iff.mpr hi).symm
  intro dis V W h
  change V ⊔ U = W ⊔ U at h
  apply rel_iff.mpr
  simpa only [b.map_sup, inf_sup_right, dis.symm.eq_bot, sup_bot_eq] using
    congrArg (fun T => b T ⊓ D) h

theorem inf_open (b : X →σ B) (D : B) (U : X) :
    carrier b (D ⊓ b U) = openSub U ⊓ carrier b D := by
  apply SigmaSublocale.ext
  intro V W
  rw [SigmaSublocale.openSub_inf_rel, rel_iff, rel_iff, b.map_inf, b.map_inf,
    inf_comm D, inf_assoc, inf_assoc]

theorem inf_closed (b : X →σ B) {D E : B} {U : X} (c : IsCompl (b U) E) :
    carrier b (D ⊓ E) = closedSub U ⊓ carrier b D := by
  apply SigmaSublocale.ext
  intro V W
  rw [SigmaSublocale.closedSub_inf_rel, rel_iff, rel_iff, b.map_sup, b.map_sup,
    inf_sup_right, inf_sup_right]
  constructor
  · intro h
    have aux (T : B) : T ⊓ D ⊔ b U ⊓ D = T ⊓ (D ⊓ E) ⊔ b U ⊓ D := by
      rw [inf_comm D E, ← inf_assoc, ← inf_sup_right, ← inf_sup_right,
        sup_inf_right, c.symm.sup_eq_top, inf_top_eq]
    rw [aux, h, ← aux]
  intro h
  have eq := congrArg (fun T => T ⊓ E) h
  simpa only [inf_sup_right, inf_right_comm (b U) D E, c.inf_eq_bot, bot_inf_eq,
    sup_bot_eq, inf_assoc] using eq

theorem lift_increasing (p : X →σ B) (onto : Function.Surjective p)
    {V : ℕ → B} (h : Monotone V) :
    ∃ W : ℕ → X, Monotone W ∧ ∀ i, p (W i) = V i := by
  choose U eq using fun i => onto (V i)
  let W : ℕ → X := Nat.rec (U 0) fun n w => w ⊔ U (n + 1)
  refine ⟨W, monotone_nat_of_le_succ fun _ => le_sup_left, fun i => ?_⟩
  induction i with
  | zero => exact eq 0
  | succ i ih =>
    change p (W i ⊔ U (i+1)) = V (i+1)
    rw [p.map_sup, ih, eq, sup_eq_right.mpr (h (Nat.le_succ i))]

open Certification EventTask
variable {Y : Type u} [SigmaFrame Y] {j : X →σ Y} {A : Y}

theorem promotion_iff :
    IdealPromotionAt j A ↔ IncreasingPromotion (carrier j A).Quotient := by
  rw [idealPromotion_iff]
  constructor
  · intro h U mono cov
    choose V inc eq using fun k => lift_increasing _ (onto j A) (mono k)
    obtain ⟨W, full, good⟩ := h V inc (by
      intro k
      rw [← trace_top_iff, (trace j A).map_σSup, funext (eq k), cov k])
    refine ⟨_, ((trace j A).map_σSup W).symm.trans (trace_top_iff.mpr full), fun i k => ?_⟩
    obtain ⟨n, le⟩ := good i k
    exact ⟨n, (trace_le_iff.mpr le).trans (eq k n).le⟩
  intro h U mono cov
  let f (k n) := trace j A (U k n)
  obtain ⟨V, full, good⟩ := h f (fun k _ _ le =>
    (trace j A).monotone (mono k le)) (fun k =>
      ((trace j A).map_σSup _).symm.trans (trace_top_iff.mpr (cov k)))
  choose W e using fun i => onto j A (V i)
  refine ⟨W, trace_top_iff.mp (by rw [(trace j A).map_σSup, funext e, full]), fun i k => ?_⟩
  obtain ⟨n, le⟩ := good i k
  exact ⟨n, trace_le_iff.mp ((e i).le.trans le)⟩

theorem locallyCompact_iff [IsRegularσFrame X] (base : HasBasis X) :
    LocallyCompact (carrier j A).Quotient ↔ IdealPromotionAt j A := by
  let _ := regular_image _ (onto j A)
  exact (promotion_iff_locallyCompact (base.image _ (onto j A))).symm.trans promotion_iff.symm

/-- A measured version of the locally compact subspace theorem. -/
theorem subspace_iff [IsRegularσFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
    {fit : IsFitted X} (faith : Random.IsFaithful μ) (base : HasBasis X)
    (lc : LocallyCompact X) (D : Hull μ fit) :
    LocallyCompact (carrier (embed μ fit) D).Quotient ↔
      SimpleExtension.LocallyClosed (embed μ fit) D := by
  have h := (ideal_iff_locallyCompact (injective_of_faithful μ fit faith) base).mpr lc
  exact (locallyCompact_iff base).trans (relative_iff h)

end carrier
end Conditioning
end
end LocaleLean.Integration
