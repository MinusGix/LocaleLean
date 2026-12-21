/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullImage

/-! # Detection by nulls forces local σ-finiteness

Nonzero parts with no finite-price neighbourhood cannot be ignored.
Already separation by null traces on a principal interval forces
the whole interval to lie in a countable union of finite-price opens.
Neither fittedness nor realization of ideals is needed for this direction.
-/

namespace SigmaValuation
open Order BoundedJoinIdeal SigmaSublocale SigmaCompleteLattice
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} {A B : SigmaSublocale X}

/-- Every nonzero part of A contains a nonzero zero-price part. -/
def DetectsBelow (μ : SigmaValuation X) (A : SigmaSublocale X) : Prop :=
  ∀ B ≤ A, B ≠ ⊥ → ∃ N ≤ B, N ≠ ⊥ ∧ μ.outerSub N = 0

def FiniteOpenCover (μ : SigmaValuation X) (A : SigmaSublocale X) : Prop :=
  ∃ u : ℕ → X, (∀ i, μ (u i) ≠ ⊤) ∧ A ≤ openSub (σSup u)

theorem detectsBelow_top : μ.DetectsBelow ⊤ ↔ μ.NullDetects :=
  ⟨fun h A => h A le_top,fun h A _ => h A⟩

theorem finiteOpenCover_top : μ.FiniteOpenCover ⊤ ↔ μ.IsSigmaFiniteValuation := by
  constructor
  · rintro ⟨u,k,l⟩
    rw [← openSub_top,openSub_le_openSub_iff] at l
    exact μ.sigmaFinite_of_cover u k (top_unique l)
  intro h
  obtain ⟨u,_,cov,fin⟩ := IsSigmaFiniteValuation.exists_cover (μ := μ)
  exact ⟨u,fin,by rw [cov,openSub_top]⟩

theorem detectsBelow_of_inj (j : Set.InjOn (trace μ.nullPieces_lower) (Set.Iic A)) :
    μ.DetectsBelow A := by
  intro B b n
  by_contra! k
  apply n
  apply j b (show (⊥ : SigmaSublocale X) ≤ A from bot_le)
  apply Subtype.ext
  refine Set.Subset.antisymm (fun p h => ?_) (fun p h => ?_)
  · exact (Classical.byContradiction fun z => k _ h z p.property : p.val = ⊥).le
  exact (show p.val ≤ ⊥ from h).trans bot_le

theorem DetectsBelow.inj (h : μ.DetectsBelow A) (fit : IsFitted X) :
    Set.InjOn (trace μ.nullPieces_lower) (Set.Iic A) := by
  have step {B C : SigmaSublocale X} (l : B ≤ A)
      (e : trace μ.nullPieces_lower B ≤ trace μ.nullPieces_lower C) : B ≤ C := by
    apply fit C
    intro u m
    by_contra r
    have n : B ⊓ closedSub u ≠ ⊥ := fun z => r
      ((openSub_isCompl_closedSub _).le_left_iff.mpr (disjoint_iff.mpr z))
    obtain ⟨N,s,w,g⟩ := h _ (inf_le_left.trans l) n
    have k : N ≤ C := e (show (⟨N,g⟩ : μ.nullPieces) ∈ (trace μ.nullPieces_lower B).val
      from s.trans inf_le_left)
    exact w (bot_unique ((openSub_isCompl_closedSub _).disjoint (k.trans m)
      (s.trans inf_le_right)))
  exact fun _ p _ q e => le_antisymm (step p e.le) (step q e.ge)

theorem DetectsBelow.atoms (h : μ.DetectsBelow A) (P : SigmaSublocale X)
    (l : P ≤ A) (p : IsAtom P) : μ.outerSub P = 0 := by
  obtain ⟨N,e,n,r⟩ := h P l p.ne_bot
  exact (p.le_iff.mp e).resolve_left n ▸ r

/-- Apply the countable intersection theorem at zero to the *full*
region order. No hypothesis on the completion of the null order enters. -/
theorem DetectsBelow.finite_cover (h : μ.DetectsBelow A) : μ.FiniteOpenCover A := by
  let f := fun x => A ⊓ closedSub x
  let S := f '' {v | μ v ≠ ⊤}
  have b : μ ⊥ ≠ ⊤ := μ.map_bot.trans_ne ENNReal.zero_ne_top
  have glb : IsGLB S ⊥ := by
    refine ⟨fun _ _ => bot_le,fun B d => ?_⟩
    by_contra k
    have e := d (Set.mem_image_of_mem f b)
    obtain ⟨N,l,n,z⟩ := h B (e.trans inf_le_left) (fun g => k g.le)
    obtain ⟨x,u,q⟩ := exists_finite_mem_of_outerFilter_lt_top
      (μ := μ) (F := OpenFilter.neighFilter N) (z.trans_lt ENNReal.zero_lt_top)
    have v := l.trans (d (Set.mem_image_of_mem f q.ne))
    exact n (bot_unique ((openSub_isCompl_closedSub x).disjoint u (v.trans inf_le_right)))
  obtain ⟨T,s,c,t⟩ := countableMeets_bot S glb
  have m (i : T) : ∃ v, μ v ≠ ⊤ ∧ f v = i.val := s i.property
  choose v fin eq using m
  have : Countable T := c.to_subtype
  obtain ⟨u,g⟩ := ((Set.countable_range v).insert ⊥).exists_eq_range
    (Set.insert_nonempty _ _)
  refine ⟨u,fun i => ?_,(openSub_isCompl_closedSub _).le_left_iff.mpr ?_⟩
  · rcases Set.mem_insert_iff.mp (g.symm.subset (Set.mem_range_self i)) with p|⟨j,p⟩
    · exact p.symm ▸ b
    exact p ▸ fin j
  refine disjoint_iff.mpr (bot_unique (t.2 (fun Z e => ?_)))
  let i : T := ⟨Z,e⟩
  obtain ⟨j,p⟩ := g.subset (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  exact (inf_le_inf_left A (closedSub_anti (p ▸ le_σSup u j))).trans_eq (eq i)

theorem NullDetects.sigmaFinite (h : μ.NullDetects) : μ.IsSigmaFiniteValuation :=
  finiteOpenCover_top.mp (detectsBelow_top.mpr h).finite_cover

end SigmaValuation
