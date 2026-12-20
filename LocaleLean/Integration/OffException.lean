/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExtendCongruence

/-! # Agreement off an exact exception

Two Gδ regions agree off an exact exception if adjoining that same
exception makes them equal. This is a σ-congruence. In particular all
exact nulls may be collapsed without identifying any two tests that
fail to agree off a single exact null.
-/

open Order SigmaSublocale SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : SigmaValuation X}
local notation "Q" => (μ.exactPieces)
local notation "L" => SigmaSublocale X
namespace ExactChange
variable {R : μ.exactPieces → μ.exactPieces → Prop} (h : TestCongruence R)


theorem common (s : ℕ → Q) : ∃ t : Q, ∀ i, (s i).val.val ≤ t.val.val := by
  let f := fun i => (s i).val.val
  have z := μ.nullPieces_closed (Set.range f)
    (by rintro _ ⟨i,rfl⟩; exact (s i).val.property) (Set.countable_range _)
  obtain ⟨p,l,r⟩ := null_gdelta_envelope μ ⟨_,z⟩
  exact ⟨⟨p,r⟩,fun i => (_root_.le_sSup (Set.mem_range_self i)).trans
    (show SupSet.sSup (Set.range f) ≤ p.val from l)⟩

theorem common_pair (p q : Q) :
    ∃ t : Q, p.val.val ≤ t.val.val ∧ q.val.val ≤ t.val.val := by
  obtain ⟨t,e⟩ := μ.exact_sup p q
  exact ⟨t,le_sup_left.trans e.ge,le_sup_right.trans e.ge⟩

theorem enlarge {A B c d : SigmaSublocale X} (k : A ⊔ c = B ⊔ c) (l : c ≤ d) :
    A ⊔ d = B ⊔ d := by
  rw [← sup_eq_right.mpr l,← sup_assoc,k,sup_assoc,sup_eq_right.mpr l]

def away (μ : SigmaValuation X) : SigmaSublocale (Delta X) where
  rel a b := ∃ p : μ.exactPieces, a.region ⊔ p.val.val = b.region ⊔ p.val.val
  equiv := by
    have g : IsGDelta (⊥ : L) := by rw [← openSub_bot]; exact Delta.ofOpen _
    refine ⟨fun _ => ⟨⟨⟨⊥,μ.outerSub_bot⟩,g⟩,rfl⟩,?_,?_⟩
    · rintro _ _ ⟨p,l⟩
      exact ⟨p,l.symm⟩
    rintro _ _ _ ⟨p,l⟩ ⟨q,k⟩
    obtain ⟨t,i,j⟩ := common_pair p q
    exact ⟨t,(enlarge l i).trans (enlarge k j)⟩
  inf_congr {a b c d} := by
    rintro ⟨p,l⟩ ⟨q,k⟩
    obtain ⟨t,i,j⟩ := common_pair p q
    refine ⟨t,?_⟩
    change (a.region ⊔ c.region) ⊔ _ = (b.region ⊔ d.region) ⊔ _
    rw [sup_right_comm,enlarge l i,sup_assoc,sup_comm _ c.region,enlarge k j]
    ac_rfl
  σSup_congr {s t} := by
    intro l
    choose p k using l
    obtain ⟨q,i⟩ := common p
    refine ⟨q,?_⟩
    change (⨅ n, (s n).region) ⊔ _ = (⨅ n, (t n).region) ⊔ _
    rw [iInf_sup_eq,iInf_sup_eq]
    exact iInf_congr fun n => enlarge (k n) (i n)

theorem away_le (R : μ.exactPieces → μ.exactPieces → Prop) : away μ ≤ extend R := by
  apply least
  intro p q _
  obtain ⟨t,l,k⟩ := common_pair p q
  exact ⟨t,(sup_eq_right.mpr l).trans (sup_eq_right.mpr k).symm⟩

end ExactChange
end SigmaValuation
end
