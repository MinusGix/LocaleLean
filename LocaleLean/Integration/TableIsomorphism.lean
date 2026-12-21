/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CalibrationFamilies

/-! # Invariance of calibration under relabeling of a table

A relabeling preserves the operation, the recovered tests and the
priced family. On a fixed σ-frame, an additive symmetry fixing all
idempotents preserves the tests automatically.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace NullMixtures
variable {D E X : Type*} [SigmaFrame X]
  {a : D → D → D} {b : E → E → E} {Z : X → Set D} {W : X → Set E}
  {e : D ≃ E} {p q : D} {x : X} {A : SigmaSublocale X}
  {H : Set (D × (SigmaSublocale X → ℝ≥0∞))}
  {K : Set (E × (SigmaSublocale X → ℝ≥0∞))}

structure TableIso (a : D → D → D) (Z : X → Set D) (b : E → E → E)
    (W : X → Set E) (e : D ≃ E) : Prop where
  add : ∀ p q, e (a p q) = b (e p) (e q)
  test : ∀ p x, e p ∈ W x ↔ p ∈ Z x

namespace TableIso
variable (h : TableIso a Z b W e)
include h

omit [SigmaFrame X] in
theorem symm : TableIso b W a Z e.symm where
  add p q := e.injective (by simp [h.add])
  test p x := by simpa only [Equiv.apply_symm_apply] using (h.test (e.symm p) x).symm

omit [SigmaFrame X] in
theorem sub : summand b (e p) (e q) ↔ summand a p q := by
  constructor
  · rintro ⟨r,k⟩
    obtain ⟨s,rfl⟩ := e.surjective r
    exact ⟨s,e.injective ((h.add _ _).trans k)⟩
  rintro ⟨r,rfl⟩
  exact ⟨_,(h.add p r).symm⟩

theorem carried : lives b W (e p) A ↔ lives a Z p A := by
  unfold lives
  rw [e.surjective.forall]
  simp only [h.sub,h.test]

theorem part : partOf b W (e p) A (e q) ↔ partOf a Z p A q := by
  unfold partOf
  rw [h.sub,h.carried,and_congr_right_iff]
  intro _
  refine and_congr_right fun _ => ?_
  rw [e.surjective.forall]
  simp only [h.sub,h.carried]

omit [SigmaFrame X] in
theorem times (p : D) (n : ℕ) :
    e (repeatAdd a p n p) = repeatAdd b (e p) n (e p) := by
  induction n with
  | zero => rfl
  | succ n k => rw [repeatAdd,repeatAdd,h.add,k]

theorem transport {t ref rates} (k : Quoted a Z ref rates x p t) :
    Quoted b W (e ref) rates x (e p) t := by
  induction k with
  | piece r n B k =>
    exact .piece _ _ _ (by rw [← h.times,h.part]; exact k)
  | sum _ _ l r =>
    rw [h.add]
    exact .sum l r

theorem lower (hH : ∀ p r, (p, r) ∈ H → (e p, r) ∈ K)
    {t} (k : Certificate a Z H x p t) : Certificate b W K x (e p) t := by
  induction k with
  | zero => exact .zero _
  | quote m k => exact .quote (hH _ _ m) (h.transport k)
  | sum _ _ l r =>
    rw [h.add]
    exact .sum l r

omit [SigmaFrame X] in
theorem outside : exposed b W x (e p) ↔ exposed a Z x p := by
  unfold exposed
  rw [e.surjective.exists]
  simp only [← h.add,Equiv.apply_eq_iff_eq,h.test]

theorem bound (hH : ∀ p r, (p, r) ∈ H → (e p, r) ∈ K) (p : D) (x : X) :
    recoverPrice a Z H x p ≤ recoverPrice b W K x (e p) := by
  rw [recoverPrice,recoverPrice,h.outside]
  split
  · exact le_rfl
  refine iSup₂_le ?_
  rintro t ⟨q,s,k⟩
  exact le_iSup₂_of_le t ⟨_,h.sub.mpr s,h.lower hH k⟩ le_rfl

theorem read (hH : ∀ p r, (e p, r) ∈ K ↔ (p, r) ∈ H) (p : D) (x : X) :
    recoverPrice b W K x (e p) = recoverPrice a Z H x p := by
  have k (q r) : (q, r) ∈ K → (e.symm q, r) ∈ H := by
    rw [← hH,Equiv.apply_symm_apply]
    exact id
  exact le_antisymm (by simpa using h.symm.bound k (e p) x)
    (h.bound (fun t u => (hH t u).mpr) p x)

end TableIso
end NullMixtures

namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] {e : SigmaValuation X ≃ SigmaValuation X}

theorem tableIso_of_fixed (a : ∀ p q, e (p.plus q) = (e p).plus (e q))
    (k : ∀ b, b.plus b = b → e b = b) : TableIso plus atZero plus atZero e where
  add := a
  test p x := by
    let I := SigmaIdeal.principal x
    let b := I.probe.onOpens
    have r (q : SigmaValuation X) : q ∈ atZero x ↔ b.plus q = b := by
      rw [absorbs_iff]
      refine ⟨fun z y f => q.zeroIdeal.down_closed' ?_ z,fun m => ?_⟩
      · exact SigmaIdeal.mem_principal.mp (show y ∈ I from
          I.probe_zero.mp ((I.probe_binary _).resolve_right f))
      exact m _ ((I.probe_zero.mpr (SigmaIdeal.self_mem_principal x)).trans_ne ENNReal.zero_ne_top)
    have t : e b = b := k _ (idempotent_iff.mpr fun _ => I.probe_binary _)
    rw [r,r,← e.injective.eq_iff (a := b.plus p),a,t]

namespace FiniteLaw
variable {H : Set (FiniteLaw X)}

theorem fixed_of_formula (h : ∀ p x, recoverPrice plus atZero (marked H) x p = p x)
    (a : ∀ p q, e (p.plus q) = (e p).plus (e q))
    (k : ∀ b, b.plus b = b → e b = b) (m : ∀ μ ∈ H, e μ.val = μ.val)
    (p : SigmaValuation X) : e p = p := by
  have z (q r) : (e q, r) ∈ marked H ↔ (q, r) ∈ marked H := by
    simp only [marked,Set.mem_image,Prod.mk.injEq]
    exact exists_congr fun μ => and_congr_right fun t => by rw [← e.injective.eq_iff
      (a := μ.val) (b := q),m μ t]
  exact SigmaValuation.ext fun x => by
    simpa only [h] using (tableIso_of_fixed a k).read z p x

end FiniteLaw
end SigmaValuation
end
