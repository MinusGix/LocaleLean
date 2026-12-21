/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TestCongruence

/-! # Extending a congruence from exact nulls to arbitrary Gδ tests

Cut each Gδ by every exact null. The cuts are exact nulls and preserve
binary joins and nonempty sequence meets. Testing the old congruence
on all these cuts gives an extension. Thus even the *least* extension
imposes no unintended identifications.
-/

open Order SigmaSublocale SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : SigmaValuation X}
local notation "Q" => (μ.exactPieces)
local notation "L" => SigmaSublocale X
namespace ExactChange
variable {R : μ.exactPieces → μ.exactPieces → Prop} (h : TestCongruence R)


def includeTest (p : Q) : Delta X := ⟨p.val.val,p.property⟩

def cut (p : Q) (d : Delta X) : Q :=
  ⟨⟨d.region ⊓ p.val.val,μ.nullPieces_lower inf_le_right p.val.property⟩,
    (d ⊔ includeTest p).gdelta⟩

theorem cut_inf (p : Q) (a b : Delta X) :
    IsLUB {cut p a,cut p b} (cut p (a ⊓ b)) :=
  (exact_lub _ _ _).mpr (inf_sup_right _ _ _)

theorem cut_sup (p : Q) (f : ℕ → Delta X) :
    IsGLB (Set.range (fun i => cut p (f i))) (cut p (σSup f)) := by
  apply (exact_glb _ _).mpr
  change (⨅ i, (f i).region) ⊓ p.val.val = ⨅ i, (f i).region ⊓ p.val.val
  refine le_antisymm (_root_.le_iInf fun i => inf_le_inf_right _ ?_) ?_
  · exact _root_.iInf_le _ _
  exact le_inf (_root_.le_iInf fun i => (_root_.iInf_le _ i).trans inf_le_left)
    ((_root_.iInf_le _ 0).trans inf_le_right)

def byCuts (h : TestCongruence R) : SigmaSublocale (Delta X) where
  rel a b := ∀ p, R (cut p a) (cut p b)
  equiv := ⟨fun _ _ => h.equiv.refl _,fun l p => h.equiv.symm (l p),
    fun l m p => h.equiv.trans (l p) (m p)⟩
  inf_congr l m p := h.sup (l p) (m p) (cut_inf _ _ _) (cut_inf _ _ _)
  σSup_congr l p := h.meet (fun i => l i p) (cut_sup _ _) (cut_sup _ _)

theorem cut_glb (a p : Q) :
    IsGLB (Set.range fun i : ℕ => if i = 0 then a else p) (cut p (includeTest a)) := by
  refine ⟨?_,fun z k => show z.val.val ≤ a.val.val ⊓ p.val.val from le_inf
    (show z ≤ a from k (Set.mem_range_self 0)) (show z ≤ p from k (Set.mem_range_self 1))⟩
  rintro _ ⟨i,rfl⟩
  dsimp only
  split
  · exact show a.val.val ⊓ p.val.val ≤ a.val.val from inf_le_left
  exact show a.val.val ⊓ p.val.val ≤ p.val.val from inf_le_right

theorem cuts_iff (a b : Q) :
    (byCuts h).rel (includeTest a) (includeTest b) ↔ R a b := by
  constructor
  · intro l
    obtain ⟨p,e⟩ := μ.exact_sup a b
    have m (c : Q) (k : c.val.val ≤ a.val.val ⊔ b.val.val) :
        cut p (includeTest c) = c :=
      μ.exactEmbedding.injective (inf_eq_left.mpr (k.trans e.ge))
    have u := l p
    rwa [m a le_sup_left,m b le_sup_right] at u
  intro l p
  refine h.meet ?_ (cut_glb a p) (cut_glb b p)
  intro i
  split
  · exact l
  exact h.equiv.refl _

def extend (R : μ.exactPieces → μ.exactPieces → Prop) : SigmaSublocale (Delta X) :=
  generated fun c d => ∃ a b, R a b ∧ includeTest a = c ∧ includeTest b = d

theorem least {T : SigmaSublocale (Delta X)}
    (k : ∀ a b, R a b → T.rel (includeTest a) (includeTest b)) : T ≤ extend R := by
  apply le_generated
  rintro c d ⟨a,b,l,rfl,rfl⟩
  exact k a b l

include h in
theorem extend_iff (a b : Q) :
    (extend R).rel (includeTest a) (includeTest b) ↔ R a b := by
  have e : byCuts h ≤ extend R := least fun _ _ => (cuts_iff h _ _).mpr
  exact ⟨fun k => (cuts_iff h _ _).mp (e _ _ k),fun k => rel_generated ⟨a,b,k,rfl,rfl⟩⟩

end ExactChange
end SigmaValuation
end
