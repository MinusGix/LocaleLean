/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DeltaRealization

/-! # Congruences of the order of exact exceptions

Only binary joins and sequence meets enter the definition. Every
change of observations induces one such relation by comparing the
inverse images. No hypothesis on the new logic is needed.
-/

namespace Order

structure TestCongruence {P : Type*} [PartialOrder P] (R : P → P → Prop) : Prop where
  equiv : Equivalence R
  sup : ∀ {a b c d e f}, R a b → R c d → IsLUB {a,c} e → IsLUB {b,d} f → R e f
  meet : ∀ {s t : ℕ → P} {a b}, (∀ n, R (s n) (t n)) →
    IsGLB (Set.range s) a → IsGLB (Set.range t) b → R a b

end Order

open Order SigmaSublocale SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : SigmaValuation X}
local notation "Q" => (μ.exactPieces)
local notation "L" => SigmaSublocale X

theorem exact_lub (a b c : Q) :
    IsLUB {a,b} c ↔ c.val.val = a.val.val ⊔ b.val.val := by
  have t (d : Q) (e : d.val.val = a.val.val ⊔ b.val.val) : IsLUB {a,b} d := by
    refine ⟨?_,fun z k => show d.val.val ≤ z.val.val from e.le.trans (sup_le
      (k (Set.mem_insert _ _)) (k (Set.mem_insert_of_mem _ rfl)))⟩
    rintro u (rfl|k)
    · exact le_sup_left.trans e.ge
    rw [Set.mem_singleton_iff.mp k]
    exact le_sup_right.trans e.ge
  obtain ⟨d,h⟩ := μ.exact_sup a b
  exact ⟨fun k => (congrArg μ.exactEmbedding (k.unique (t d h))).trans h,t _⟩

theorem exact_glb (s : ℕ → Q) (a : Q) :
    IsGLB (Set.range s) a ↔ a.val.val = ⨅ i, (s i).val.val := by
  have t (d : Q) (e : d.val.val = ⨅ i, (s i).val.val) : IsGLB (Set.range s) d := by
    refine ⟨?_,fun z k => show z.val.val ≤ d.val.val from
      (_root_.le_iInf fun i => show z.val.val ≤ (s i).val.val from k
        (Set.mem_range_self i)).trans e.ge⟩
    rintro _ ⟨i,rfl⟩
    exact e.le.trans (_root_.iInf_le _ i)
  obtain ⟨d,h⟩ := μ.exact_meet s
  exact ⟨fun k => (congrArg μ.exactEmbedding (k.unique (t d h))).trans h,t _⟩

def exactKernel (μ : SigmaValuation X) (b : X →σ Y) (p q : μ.exactPieces) :=
  pullback b p.val.val = pullback b q.val.val

theorem exact_relation (μ : SigmaValuation X) (b : X →σ Y) :
    TestCongruence (μ.exactKernel b) where
  equiv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  sup := by
    intro a c d e f g h k l m
    unfold exactKernel at *
    rw [(exact_lub _ _ _).mp l,(exact_lub _ _ _).mp m,pullback_sup,pullback_sup,h,k]
  meet := by
    intro s t a c k l m
    unfold exactKernel at *
    rw [(exact_glb _ _).mp l,(exact_glb _ _).mp m,
      (coframe_pullback _).map_iInf,(coframe_pullback _).map_iInf]
    exact iInf_congr k

end SigmaValuation
end
