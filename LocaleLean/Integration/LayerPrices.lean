/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LayerHull
import LocaleLean.Integration.CoinRegions

/-! # Price and null tests for arbitrary rules between two layers -/

namespace Order.IsRare
variable {L M : Type*} [CompleteLattice L] [CompleteLattice M] {a b : L}

theorem bot : IsRare (⊥ : L) := fun _ h => by rwa [bot_sup_eq] at h

theorem mono (h : IsRare b) (le : a ≤ b) : IsRare a :=
  fun c cover => h c (cover.trans (sup_le_sup le le_rfl))

theorem sup_iff : IsRare (a ⊔ b) ↔ IsRare a ∧ IsRare b := by
  refine ⟨fun h => ⟨h.mono le_sup_left,h.mono le_sup_right⟩,?_⟩
  rintro ⟨h,k⟩ c le
  rw [sup_assoc] at le
  exact k _ (h _ le)

theorem prod_iff (a : L) (b : M) : IsRare (a,b) ↔ IsRare a ∧ IsRare b :=
  ⟨fun h => ⟨fun c k => (h (c,⊤) ⟨k,le_sup_right⟩).1,
    fun c k => (h (⊤,c) ⟨le_sup_right,k⟩).2⟩,fun h _ le => ⟨h.1 _ le.1,h.2 _ le.2⟩⟩

theorem not_top [Nontrivial L] : ¬ IsRare (⊤ : L) :=
  fun h => top_ne_bot (bot_unique (h ⊥ le_sup_left))

end Order.IsRare

namespace LayerRule
open SigmaSublocale SigmaValuation Order Observable
noncomputable section
variable {X Y Z : Type*} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  (F : LayerRule X Y) (μ : SigmaValuation Z) [μ.IsFiniteValuation]
  (fit : IsFitted Z) (e : SigmaSublocale X × SigmaSublocale Y ≃o SigmaSublocale Z)
  (fx : IsFitted X) (fy : IsFitted Y) (faith : Random.IsFaithful μ)

/-- The unique possible law for the given prices. -/
def induced (F : LayerRule X Y) (μ : SigmaValuation Z) (fit : IsFitted Z)
    (e : SigmaSublocale X × SigmaSublocale Y ≃o SigmaSublocale Z) :=
  μ.along fit (F.regions.symm.trans e)

def family := Set.range (F.regions.symm ∘ openSub)

include fx fy
theorem price (A : SigmaSublocale X) (B : SigmaSublocale Y) :
    (F.induced μ fit e).outerSub (F.regions (A,B)) =
      μ.outerSub (e (A,B ⊔ F.forced A)) := by
  rw [induced,μ.along_fittedHull,F.hull fx fy,OrderIso.trans_apply,OrderIso.symm_apply_apply]

include faith
theorem zero (A : SigmaSublocale X) (B : SigmaSublocale Y) :
    (F.induced μ fit e).outerSub (F.regions (A,B)) = 0 ↔
      IsRare A ∧ IsRare B ∧ IsRare (F.forced A) := by
  rw [F.price μ fit e fx fy,Random.null_iff_rare μ fit faith,IsRare.map_iff,
    IsRare.prod_iff,IsRare.sup_iff]

include e fit in
/-- Recovery of the old null order in these coordinates. -/
theorem nulls_iff :
    ReflectsNulls F.family ↔ ∀ A, IsRare A → IsRare (F.forced A) := by
  rw [family,← μ.along_nulls_iff fit faith e F.regions.symm]
  constructor
  · intro h A a
    apply ((F.zero μ fit e fx fy faith A ⊥).mp ((h _).mpr ?_)).2.2
    rw [OrderIso.symm_apply_apply,Random.null_iff_rare μ fit faith,IsRare.map_iff,
      IsRare.prod_iff]
    exact ⟨a,IsRare.bot⟩
  intro h W
  obtain ⟨⟨A,B⟩,rfl⟩ := F.regions.surjective W
  rw [OrderIso.symm_apply_apply,Random.null_iff_rare μ fit faith,IsRare.map_iff,
    IsRare.prod_iff]
  exact (F.zero μ fit e fx fy faith A B).trans
    ⟨fun k => ⟨k.1,k.2.1⟩,fun k => ⟨k.1,k.2,h A k.1⟩⟩

include e fit in
/-- To recover every price, test the force of just the entire first layer. -/
theorem prices_iff : ReflectsPrices F.family ↔ IsRare (F.forced ⊤) := by
  rw [family,← μ.along_prices_iff fit faith e F.regions.symm]
  constructor
  · intro h
    have eq := h (F.regions (⊤,⊥))
    rw [OrderIso.symm_apply_apply] at eq
    have k := (F.price μ fit e fx fy ⊤ ⊥).symm.trans eq
    rw [bot_sup_eq] at k
    have split (A : SigmaSublocale X) (B : SigmaSublocale Y) :
        μ.outerSub (e (A,B)) = μ.outerSub (e (A,⊥)) + μ.outerSub (e (⊥,B)) := by
      have d : Disjoint (A, (⊥ : SigmaSublocale Y)) ((⊥ : SigmaSublocale X),B) :=
        disjoint_iff.mpr (Prod.ext (inf_bot_eq A) (bot_inf_eq B))
      rw [show (A,B) = (A,⊥) ⊔ (⊥,B) from Prod.ext (sup_bot_eq A).symm (bot_sup_eq B).symm,
        e.map_sup]
      exact (μ.outerSubValuation fit).map_sup_of_Disjoint (disjoint_iff.mpr
        (by rw [← e.map_inf,d.eq_bot,e.map_bot]))
    rw [split] at k
    have z := (ENNReal.add_right_inj (ne_top_of_le_ne_top (μ.measure_ne_top _)
      (μ.outerSub_le_top _))).mp (k.trans (add_zero _).symm)
    rw [Random.null_iff_rare μ fit faith,IsRare.map_iff,IsRare.prod_iff] at z
    exact z.2
  intro h W
  obtain ⟨⟨A,B⟩,rfl⟩ := F.regions.surjective W
  rw [OrderIso.symm_apply_apply]
  refine (F.price μ fit e fx fy A B).trans ?_
  let N : SigmaSublocale X × SigmaSublocale Y := (⊥,F.forced A)
  have z : μ.outerSub (e N) = 0 := (Random.null_iff_rare μ fit faith _).mpr
    ((IsRare.map_iff e _).mpr ((IsRare.prod_iff _ _).mpr
      ⟨IsRare.bot,h.mono (F.forced_mono le_top)⟩))
  rw [show (A,B ⊔ F.forced A) = (A,B) ⊔ N from Prod.ext (sup_bot_eq A).symm rfl,e.map_sup]
  exact le_antisymm (((μ.outerSubValuation fit).map_sup _ (e N)).trans
    (by change μ.outerSub _ + μ.outerSub _ ≤ _; rw [z,add_zero])) (μ.outerSub_mono le_sup_left)

end
end LayerRule
