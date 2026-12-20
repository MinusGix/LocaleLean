/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.ExactActions
import LocaleLean.Integration.NullMaps

/-! # Coframe maps from their action on exact exceptions alone

Four tests in the small partial orders suffice. The extension theorem
works for different laws on different σ-frames. We require a cover by
nulls on each side. On the source of inverse image only principal
σ-ideals are needed, on the target we use a countable basis.
-/

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

theorem IsGDelta.binary_sup {A B : SigmaSublocale X} (a : IsGDelta A) (b : IsGDelta B) :
    IsGDelta (A ⊔ B) := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  let w (n : ℕ) := u (Nat.unpair n).1 ⊔ v (Nat.unpair n).2
  refine ⟨w,le_antisymm (le_iInf _ _ fun n => ?_) ?_⟩
  · rw [openSub_sup]
    exact sup_le_sup (iInf_le _ _) (iInf_le _ _)
  have eq (Z : ℕ → SigmaSublocale X) : SigmaSublocale.iInf Z = ⨅ i, Z i := iInf_eq_sInf Z
  simp only [eq]
  rw [iInf_sup_eq]
  apply _root_.le_iInf
  intro i
  rw [sup_iInf_eq]
  apply _root_.le_iInf
  intro j
  simpa only [w,Nat.unpair_pair,openSub_sup] using
    _root_.iInf_le (fun n => openSub (w n)) (Nat.pair i j)

end SigmaSublocale

namespace SigmaValuation
open Order SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] (μ : SigmaValuation X)

def exactEmbedding : ↥μ.exactPieces ↪o SigmaSublocale X :=
  OrderEmbedding.ofMapLEIff (fun p => p.val.val) (fun _ _ => Iff.rfl)

theorem exact_sup (a b : μ.exactPieces) :
    ∃ r, μ.exactEmbedding r = μ.exactEmbedding a ⊔ μ.exactEmbedding b := by
  have n : a.val.val ⊔ b.val.val ∈ μ.nullPieces := by
    rw [← _root_.sSup_pair]
    apply μ.nullPieces_closed _ _ (Set.toFinite _).countable
    intro x h
    rcases h with rfl|h
    · exact a.val.property
    rw [Set.mem_singleton_iff.mp h]
    exact b.val.property
  exact ⟨⟨⟨_,n⟩,IsGDelta.binary_sup a.property b.property⟩,rfl⟩

theorem exact_meet (s : ℕ → μ.exactPieces) :
    ∃ r, μ.exactEmbedding r = ⨅ i, μ.exactEmbedding (s i) := by
  let S := fun i => (s i).val.val
  have g := IsGDelta.iInf (G := S) fun i => (s i).property
  rw [SigmaSublocale.iInf_eq_sInf] at g
  exact ⟨⟨⟨_,μ.nullPieces_lower (_root_.iInf_le S 0) (s 0).val.property⟩,g⟩,rfl⟩

theorem exactFamily (fit : IsFitted X) (cov : SupSet.sSup μ.nullPieces = ⊤) :
    TestFamily μ.exactEmbedding where
  bot := ⟨⟨⟨⊥,μ.outerSub_bot⟩,gdelta_of_complemented fit ⟨_,isCompl_bot_top⟩⟩,rfl⟩
  sup := μ.exact_sup
  inf a b := ⟨⟨⟨a.val.val ⊓ b.val.val,μ.nullPieces_lower inf_le_left a.val.property⟩,
    (gdelta_iff_dual_lindelof fit _).mpr
      ((show IsGDelta a.val.val from a.property).dual_lindelof.sup
        (show IsGDelta b.val.val from b.property).dual_lindelof)⟩,rfl⟩
  meet := μ.exact_meet
  witness q := (show IsGDelta q.val.val from q.property).dual_lindelof
  determine p x z le bd := by
    let a : μ.nullPieces := ⟨x,μ.nullPieces_lower le p.val.property⟩
    exact le_trans (_root_.le_iInf fun q => _root_.le_iInf fun h => bd q h)
      (μ.eq_meet_exact fit a).ge
  bound S ct := by
    have null := μ.nullPieces_closed (μ.exactEmbedding '' S)
      (by rintro _ ⟨p,_,rfl⟩; exact p.val.property) (ct.image _)
    obtain ⟨q,le,g⟩ := null_gdelta_envelope μ ⟨_,null⟩
    exact ⟨⟨q,g⟩,fun r mem => (_root_.le_sSup (Set.mem_image_of_mem μ.exactEmbedding mem)).trans
      (show SupSet.sSup (μ.exactEmbedding '' S) ≤ q.val from le)⟩
  cover := by
    apply top_unique
    rw [← cov]
    apply _root_.sSup_le
    intro x hx
    obtain ⟨q,le,g⟩ := null_gdelta_envelope μ ⟨x,hx⟩
    exact _root_.le_iSup_of_le ⟨q,g⟩ le

variable {μ} {ν : SigmaValuation Y}

/-- No ambient lattice or open marks appear in the criterion on the left. -/
theorem exact_action_iff (fit : IsFitted X) (fy : IsFitted Y)
    (principal : SigmaFrame.HasPrincipalIdeals X) (basis : SigmaFrame.HasCountableBasis Y)
    (cx : SupSet.sSup μ.nullPieces = ⊤) (cy : SupSet.sSup ν.nullPieces = ⊤)
    (f : ↥μ.exactPieces → ↥ν.exactPieces) :
    TestAction f ↔ ∃! F : SigmaSublocale X → SigmaSublocale Y,
      IsCoframeMap F ∧ ∀ p, F p.val.val = (f p).val.val := by
  have J := μ.exactFamily fit cx
  have H := ν.exactFamily fy cy
  refine ⟨fun h => h.existsUnique J H basis.generated,?_⟩
  rintro ⟨F,⟨h,u⟩,_⟩
  refine J.action H h (f := f) u ?_
  intro x y bd
  conv_lhs => rw [h.local_cover fit (μ.cheapCovers_of_null_join principal cx) basis x]
  apply _root_.iSup_le
  intro p
  obtain ⟨q,le,g⟩ := null_gdelta_envelope μ p
  exact le_trans (inf_le_inf_left x ((h.mono (show p.val ≤ q.val from le)).trans
    (u ⟨q,g⟩).le)) (bd ⟨q,g⟩)

end SigmaValuation

namespace CantorSpace.NullPieces
open NoAlarm Order

theorem exact_action_iff (f : Exact → Exact) :
    TestAction f ↔ ∃! F : SigmaSublocale RandomOpens → SigmaSublocale RandomOpens,
      IsCoframeMap F ∧ ∀ p, F p.val.val = (f p).val.val :=
  SigmaValuation.exact_action_iff random_fitted random_fitted random_basis.principalIdeals
    random_basis all_null_join_top all_null_join_top f

end CantorSpace.NullPieces
