/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaSublocale.Dual
import LocaleLean.SigmaFrame.Lindelof

/-!
# `(SigmaSublocale α)ᵒᵈ` is σ-Lindelöf (Manuell Cor 2.53)

The frame of σ-frame congruences `C(L) = (SigmaSublocale α)ᵒᵈ` is σ-Lindelöf.

**Direct proof (avoiding the full Madden bijection).** A cover of
`⊤_{(SigmaSublocale α)ᵒᵈ}` corresponds to a family of σ-sublocales whose
joint relation-generation contains every pair. In particular `(⊥, ⊤)` is in
the generated relation, and any single `GeneratedRelSet` derivation uses
only countably many base rules. Restricting to the countably many `Y`'s
actually invoked gives a countable subcover — because once a σ-congruence
relates `⊥` and `⊤`, it relates every pair (by `inf_congr` with anything,
plus transitivity).

## References

* Manuell, *Congruence frames of frames and κ-frames*, Cor 2.53.
-/

universe u

open SigmaSublocale

namespace SigmaSublocale

variable {α : Type u} [SigmaFrame α]

/-! ### Monotonicity and countable support of `GeneratedRelSet` -/

theorem GeneratedRelSet.mono {rels rels' : Set (α → α → Prop)}
    (h : rels ⊆ rels') {a b : α} (hab : GeneratedRelSet rels a b) :
    GeneratedRelSet rels' a b := by
  induction hab with
  | base hr hab => exact GeneratedRelSet.base (h hr) hab
  | refl a => exact GeneratedRelSet.refl a
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | inf_congr _ _ ih₁ ih₂ => exact ih₁.inf_congr ih₂
  | σSup_congr _ ih => exact GeneratedRelSet.σSup_congr ih

/-- Any derived pair in a generated σ-congruence uses only countably many
base relations. -/
theorem GeneratedRelSet.exists_countable {rels : Set (α → α → Prop)} :
    ∀ {a b : α}, GeneratedRelSet rels a b →
      ∃ rels' ⊆ rels, rels'.Countable ∧ GeneratedRelSet rels' a b := by
  intro a b hab
  induction hab with
  | @base r hr a b hab =>
      refine ⟨{r}, Set.singleton_subset_iff.mpr hr,
        Set.countable_singleton _, ?_⟩
      exact GeneratedRelSet.base (show r ∈ ({r} : Set _) from rfl) hab
  | refl a =>
      exact ⟨∅, Set.empty_subset _, Set.countable_empty,
        GeneratedRelSet.refl a⟩
  | symm _ ih =>
      obtain ⟨rels', hsub, hcnt, hab⟩ := ih
      exact ⟨rels', hsub, hcnt, hab.symm⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨r₁, hsub₁, hcnt₁, hab₁⟩ := ih₁
      obtain ⟨r₂, hsub₂, hcnt₂, hab₂⟩ := ih₂
      refine ⟨r₁ ∪ r₂, Set.union_subset hsub₁ hsub₂,
        hcnt₁.union hcnt₂, ?_⟩
      exact (GeneratedRelSet.mono Set.subset_union_left hab₁).trans
        (GeneratedRelSet.mono Set.subset_union_right hab₂)
  | inf_congr _ _ ih₁ ih₂ =>
      obtain ⟨r₁, hsub₁, hcnt₁, hab₁⟩ := ih₁
      obtain ⟨r₂, hsub₂, hcnt₂, hab₂⟩ := ih₂
      refine ⟨r₁ ∪ r₂, Set.union_subset hsub₁ hsub₂,
        hcnt₁.union hcnt₂, ?_⟩
      exact (GeneratedRelSet.mono Set.subset_union_left hab₁).inf_congr
        (GeneratedRelSet.mono Set.subset_union_right hab₂)
  | σSup_congr _ ih =>
      choose rels' hsub hcnt hab using ih
      refine ⟨⋃ n, rels' n, Set.iUnion_subset hsub,
        Set.countable_iUnion hcnt, GeneratedRelSet.σSup_congr (fun n => ?_)⟩
      exact GeneratedRelSet.mono (Set.subset_iUnion rels' n) (hab n)

/-! ### Everything is related once `⊥` and `⊤` are

In a σ-sublocale, if `⊥ ≡ ⊤`, then every pair is related. -/

theorem rel_of_rel_bot_top (Y : SigmaSublocale α) (h : Y.rel ⊥ ⊤) (a b : α) :
    Y.rel a b := by
  have ha : Y.rel a ⊥ := by
    have step : Y.rel (a ⊓ ⊥) (a ⊓ ⊤) := Y.inf_congr (Y.refl a) h
    rw [inf_bot_eq, inf_top_eq] at step
    exact Y.symm step
  have hb : Y.rel b ⊥ := by
    have step : Y.rel (b ⊓ ⊥) (b ⊓ ⊤) := Y.inf_congr (Y.refl b) h
    rw [inf_bot_eq, inf_top_eq] at step
    exact Y.symm step
  exact Y.trans ha (Y.symm hb)

/-! ### σ-Lindelöf of the dual frame -/

/-- **Manuell Corollary 2.53.** `(SigmaSublocale α)ᵒᵈ`, the frame of σ-frame
congruences on `α`, is σ-Lindelöf.

Note: `αᵒᵈ = α` as types (`OrderDual` is a type synonym), so
`S_dual : Set (SigmaSublocale α)ᵒᵈ` and `(sSup S_dual : (SigmaSublocale α)ᵒᵈ)`
are the same underlying set/element as `(S_dual : Set (SigmaSublocale α))`
and `sInf S_dual`. The cover condition `⊤_dual ≤ sSup S_dual` thus unfolds
to `sInf S_dual ≤ ⊥_orig = empty`, i.e., every pair is related by
`sInf S_dual`. -/
theorem isLindelof_sigmaSublocale_dual :
    Frame.IsLindelof (SigmaSublocale α)ᵒᵈ := by
  classical
  intro S_dual hcover
  -- Cover: sInf S_dual relates every pair. Use S_dual directly as Set (SigmaSublocale α).
  have hrel : (sInf S_dual).rel ⊥ ⊤ := hcover ⊥ ⊤ trivial
  -- (⊥, ⊤) is in GeneratedRelSet; extract countable support.
  have hgen : GeneratedRelSet {r | ∃ Y ∈ S_dual, r = Y.rel} ⊥ ⊤ := hrel
  obtain ⟨rels', hsub', hcnt', hgen'⟩ := GeneratedRelSet.exists_countable hgen
  have hrels_cnt : Countable ↥rels' := hcnt'.to_subtype
  -- Each r ∈ rels' lifts to some Y ∈ S_dual with r = Y.rel.
  have hpre : ∀ r : ↥rels', ∃ Y ∈ S_dual, r.1 = Y.rel := fun r => hsub' r.2
  choose ψ hψS hψeq using hpre
  refine ⟨Set.range ψ, ?_, Set.countable_range _, ?_⟩
  · rintro _ ⟨r, rfl⟩; exact hψS r
  · -- Cover condition for T_dual := range ψ: sInf (range ψ) relates every pair.
    intro a b _
    suffices h : (sInf (Set.range ψ)).rel ⊥ ⊤ from rel_of_rel_bot_top _ h a b
    -- Lift the derivation hgen' from rels' to (range ψ)-rels.
    refine GeneratedRelSet.mono ?_ hgen'
    rintro r hr
    exact ⟨ψ ⟨r, hr⟩, ⟨⟨r, hr⟩, rfl⟩, hψeq ⟨r, hr⟩⟩

end SigmaSublocale
