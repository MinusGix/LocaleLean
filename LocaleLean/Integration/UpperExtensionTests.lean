/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UpperAgreement
import LocaleLean.Integration.AboveSymmetries

/-! # Testing a coframe extension on exact null supersets

Agreement on all exact null supersets forces agreement on all null
supersets by meets. Their joins determine a lower bound. Finite
meets and complemented separation then force the upper bound too.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order.IntervalWitness
variable {L M : Type*} [Coframe L] [Coframe M] {A : L} {B : M}
  (e : Set.Icc A ⊤ ≃o Set.Icc B ⊤)
  (r : IsRare B) (k : NoBoundary B) (b : ComplementedBasis L)
  (a : CountableMeetsAt (⊥ : L)) (s : PartitionSound M)

variable {F : L → M}

variable (d : ComplementedBasis M)
include d in
theorem agrees_of_lower (m : IsCoframeMap F) (q : F A = B)
    (low : ∀ x, (e x).val ≤ F x.val) (x) : F x.val = (e x).val := by
  have : Fact (A ≤ ⊤) := ⟨le_top⟩
  have : Fact (B ≤ ⊤) := ⟨le_top⟩
  refine le_antisymm (d _ _ ?_) (low x)
  rintro C ⟨D,k⟩ v
  let y := e.symm (⟨B ⊔ D,le_sup_left,le_top⟩ : Set.Icc B ⊤)
  have j : (e y).val = B ⊔ D := congrArg Subtype.val (e.apply_symm_apply _)
  have t : x ⊓ y = ⊥ := by
    apply e.injective
    rw [e.map_inf,e.map_bot]
    apply Subtype.ext
    rw [Set.Icc.coe_inf,j,Set.Icc.coe_bot,inf_sup_left,
      inf_eq_right.mpr (e x).property.1,(k.disjoint.mono_left v).eq_bot,sup_bot_eq]
  apply k.le_left_iff.mpr
  rw [disjoint_iff]
  have l : F x.val ⊓ D ≤ B := by
    have a : D ≤ F y.val := le_sup_right.trans (j.ge.trans (low y))
    exact (inf_le_inf le_rfl a).trans (by
      rw [← m.map_inf,← Set.Icc.coe_inf,t,Set.Icc.coe_bot,q])
  exact bot_unique (k.disjoint (l.trans ((e x).property.1.trans v)) inf_le_right)

theorem agrees_of_meet (m : IsCoframeMap F) {ι : Type*} [Nonempty ι]
    (y : ι → Set.Icc A ⊤) (x : Set.Icc A ⊤) (l : x.val = ⨅ i, (y i).val)
    (k : ∀ i, F (y i).val = (e (y i)).val) : F x.val = (e x).val := by
  have : Fact (A ≤ ⊤) := ⟨le_top⟩
  have : Fact (B ≤ ⊤) := ⟨le_top⟩
  have p : x = ⨅ i, y i := Subtype.ext (l.trans (Set.Icc.coe_iInf le_top).symm)
  rw [p,Set.Icc.coe_iInf le_top,m.map_iInf,e.map_iInf,Set.Icc.coe_iInf le_top]
  exact iInf_congr k

end Order.IntervalWitness
end

open Order.IntervalWitness SigmaSublocale
namespace SigmaValuation.UpperRecovery
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {A : SigmaSublocale X} {B : SigmaSublocale Y}
  (μ : SigmaValuation X) (ν : SigmaValuation Y) [μ.IsFiniteValuation] [ν.IsFiniteValuation]
  (i : IsFitted X) (j : IsFitted Y) (f : Random.IsFaithful μ) (g : Random.IsFaithful ν)
  (v : ν.NullDetects) (z : μ.outerSub A = 0) (w : ν.outerSub B = 0)
  (e : Set.Icc A ⊤ ≃o Set.Icc B ⊤)
  {F : SigmaSublocale X → SigmaSublocale Y} (m : IsCoframeMap F)

omit [μ.IsFiniteValuation] in
include i m in
theorem agrees_null
    (h : ∀ x : Set.Icc A ⊤, μ.outerSub x.val = 0 → IsGDelta x.val → F x.val = (e x).val)
    (x : Set.Icc A ⊤) (k : μ.outerSub x.val = 0) : F x.val = (e x).val := by
  obtain ⟨G,t,l,q⟩ := μ.gdelta_envelope x.val
  let y (c : avoided x.val) : Set.Icc A ⊤ :=
    ⟨G ⊓ c.val.compl,x.property.1.trans (le_inf l c.property),le_top⟩
  have : Nonempty (avoided x.val) :=
    ⟨⟨⟨⊥,⊤,isCompl_bot_top⟩,show x.val ≤ ⊤ from le_top⟩⟩
  refine agrees_of_meet e m y x ?_ (fun c => h (y c)
    (μ.nullPieces_lower inf_le_left (q.trans k)) (t.cut i ⟨_,c.val.isCompl'.symm⟩))
  change x.val = ⨅ c : avoided x.val, G ⊓ c.val.compl
  rw [← inf_iInf,← avoidAll,avoidAll_avoided (basis_regions X),inf_eq_right.mpr l]

include i j f g v z w m in
theorem agrees_all
    (h : ∀ x : Set.Icc A ⊤, μ.outerSub x.val = 0 → F x.val = (e x).val) :
    ∀ x : Set.Icc A ⊤, F x.val = (e x).val := by
  have : Fact (A ≤ ⊤) := ⟨le_top⟩
  have : Fact (B ≤ ⊤) := ⟨le_top⟩
  have q : F A = B := (h ⊥ z).trans (congrArg Subtype.val e.map_bot)
  refine agrees_of_lower e (basis_regions Y) m q fun x => v.le j fun N l k => ?_
  let y : Set.Icc B ⊤ := ⟨B ⊔ N,le_sup_left,le_top⟩
  have a : y ≤ e x := sup_le (e x).property.1 l
  have r : ν.outerSub y.val = 0 := le_zero_iff.mp ((ν.outerSub_sup_le_add B N).trans
    (by rw [w,k,add_zero]))
  have u := (ν.samePrice_map μ j i g f e.symm y).mp ⟨y.property,r.trans w.symm⟩
  exact le_sup_right.trans ((congrArg Subtype.val (e.apply_symm_apply y)).ge.trans
    ((h _ (u.2.trans z)).ge.trans (m.mono (e.symm_apply_le.mpr a))))

end SigmaValuation.UpperRecovery
