/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExtensionOrder
import LocaleLean.Integration.NullBoolean

/-! # A single test for cocontinuity

Every extension agrees with the Boolean price on countable meets
of complemented tests. Preserving full mass on the measure carrier
is equivalent to agreement everywhere. In particular, for a faithful
finite law, every σ-valuation extension must be cocontinuous.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X : Type*} [SigmaFrame X]

open SigmaSublocale.Constructible (above)
variable {A B : SigmaSublocale X} {μ : FiniteLaw X}
  {ρ : SigmaValuation (SigmaSublocale X)}

theorem carrier_top (μ : FiniteLaw X) :
    μ.carrier = ⊤ ↔ Random.IsFaithful μ.val := by
  constructor
  · intro e a b l h
    have r : μ.carrier.rel a b := (μ.carrier_rel _ _).mpr
      (by rw [inf_eq_left.mpr l,h]; exact ⟨rfl,rfl⟩)
    rw [e] at r
    exact r
  intro h
  apply top_unique
  intro a b e
  obtain ⟨p,q⟩ := (μ.carrier_rel _ _).mp e
  exact (h _ _ inf_le_left p.symm).symm.trans (h _ _ inf_le_right q.symm)

/-- A countable Boolean envelope with no price excess. -/
theorem envelope (μ : FiniteLaw X) (A : SigmaSublocale X) :
    ∃ c : ℕ → SigmaSublocale X, (∀ n, Constructible (c n)) ∧
      A ≤ ⨅ n, c n ∧ μ.price (⨅ n, c n) = μ.price A := by
  let costs := μ.price '' above A
  have ne : costs.Nonempty := (SigmaSublocale.Constructible.nonempty A).image _
  obtain ⟨_,_,lim,mem⟩ := exists_seq_tendsto_sInf ne (OrderBot.bddBelow costs)
  choose c h e using mem
  have le : A ≤ ⨅ n, c n := le_iInf fun i => (h i).2
  refine ⟨c,fun n => (h n).1,le,le_antisymm ?_ (μ.price_mono le)⟩
  have low : μ.price (⨅ n, c n) ≤ sInf costs := by
    refine ge_of_tendsto' lim fun i => ?_
    rw [← e i]
    exact μ.price_mono (iInf_le _ i)
  refine le_trans low ?_
  rw [μ.price_envelope A]
  exact le_iInf₂ fun C m => sInf_le (Set.mem_image_of_mem _ m)

theorem price_disjoint (μ : FiniteLaw X) (d : Disjoint A B) :
    μ.price (A ⊔ B) = μ.price A + μ.price B := by
  rw [μ.price_modular,d.eq_bot,μ.price_bot,add_zero]

theorem zero_rare (z : μ.price A = 0) : Order.RareAt μ.carrier A := by
  intro B h
  have t := μ.price_modular A B
  rw [z,zero_add,full_iff.mpr h] at t
  exact full_iff.mp (le_antisymm ((μ.price_mono le_top).trans μ.price_top.le)
    (le_self_add.trans t.ge))

variable {c d : ℕ → SigmaSublocale X}

theorem join_complements (e : ∀ n, IsCompl (c n) (d n)) :
    (⨅ i, c i) ⊔ σSup d = ⊤ := by
  rw [iInf_sup_eq]
  exact top_unique (le_iInf fun i => (e i).sup_eq_top.ge.trans
    (sup_le_sup_left (le_σSup d i) _))

private theorem partial_complements (e : ∀ n, IsCompl (c n) (d n)) (n : ℕ) :
    IsComplemented (partialSup d n) ∧ Disjoint (⨅ i, c i) (partialSup d n) := by
  induction n with
  | zero =>
    rw [partialSup_zero]
    exact ⟨⟨_,isCompl_bot_top⟩,disjoint_bot_right⟩
  | succ n ih =>
    obtain ⟨⟨_,k⟩,l⟩ := ih
    rw [partialSup_succ]
    exact ⟨⟨_,(e n).symm.sup_inf k⟩,
      disjoint_sup_right.mpr ⟨(e n).disjoint.mono_left (iInf_le c n),l⟩⟩

/-- The complement join has a forced price even when the extension
does not preserve arbitrary nonempty filtered meets. -/
theorem complement_cost (h : ρ.onOpens = μ.val) (e : ∀ n, IsCompl (c n) (d n)) :
    μ.price (⨅ i, c i) + ρ (σSup d) = μ ⊤ := by
  refine le_antisymm ?_ ?_
  · rw [σSup_eq_σSup_partialSup,ρ.σcontinuous (partialSup_mono d),ENNReal.add_iSup]
    apply _root_.iSup_le
    intro n
    obtain ⟨⟨_,k⟩,l⟩ := partial_complements e n
    rw [agree_compl h k,← μ.price_disjoint l]
    exact (μ.price_mono le_top).trans μ.price_top.le
  have l : ρ ⊤ = μ ⊤ := by rw [← ρ.onOpens_top,h]
  rw [← l,← join_complements e]
  exact (ρ.map_sup _ _).trans (add_le_add_left (extension_le h _) _)

theorem agree_meet (h : ρ.onOpens = μ.val) (k : ∀ n, IsComplemented (c n)) :
    ρ (⨅ i, c i) = μ.price (⨅ i, c i) := by
  choose d e using k
  refine le_antisymm (extension_le h _) ?_
  have := finite_of_agree h
  apply (ENNReal.add_le_add_iff_right (ρ.measure_ne_top (σSup d))).mp
  rw [complement_cost h e]
  have l : ρ ⊤ = μ ⊤ := by rw [← ρ.onOpens_top,h]
  rw [← l,← join_complements e]
  exact ρ.map_sup _ _


/-- For any region there is a countable union of constructibles
complementary in price and covering the carrier together with it. -/
theorem supplement (h : ρ.onOpens = μ.val) (A : SigmaSublocale X) :
    ∃ B, μ.carrier ≤ A ⊔ B ∧ μ.price A + ρ B = μ ⊤ := by
  obtain ⟨c,ct,le,price⟩ := μ.envelope A
  choose d k _ using fun n => SigmaSublocale.Constructible.complement (ct n)
  refine ⟨σSup d,full_iff.mp ?_,price ▸ complement_cost h k⟩
  have m := μ.adjoin (δ := 0) (le_sup_left : A ≤ A ⊔ σSup d) le (by rw [price,add_zero])
  rw [add_zero,sup_comm _ (⨅ i, c i),← sup_assoc,sup_eq_left.mpr le,
    join_complements k,price_top] at m
  exact le_antisymm ((μ.price_mono le_top).trans μ.price_top.le) m

/-- The largest possible deficit is attained at a single region. -/
theorem deficit (h : ρ.onOpens = μ.val) (A : SigmaSublocale X) :
    μ.price A + ρ μ.carrier ≤ ρ A + μ ⊤ := by
  obtain ⟨B,cov,add⟩ := supplement h A
  refine le_trans (add_le_add_right ((ρ.mono cov).trans (ρ.map_sup _ _)) _) ?_
  rw [add_left_comm,add]

theorem carrier_test (h : ρ.onOpens = μ.val) :
    ρ.IsCocontinuous ↔ ρ μ.carrier = μ ⊤ := by
  rw [cocontinuous_iff h]
  refine ⟨fun e => (e _).trans μ.carrier_price,fun e A => le_antisymm (extension_le h A) ?_⟩
  have le := deficit h A
  rw [e] at le
  exact (ENNReal.add_le_add_iff_right (μ.ne_top ⊤)).mp le

theorem cocontinuous_of_faithful (h : ρ.onOpens = μ.val) (faith : Random.IsFaithful μ.val) :
    ρ.IsCocontinuous := by
  apply (carrier_test h).mpr
  rw [(μ.carrier_top).mpr faith,← ρ.onOpens_top,h]

theorem faithful_iff_extension (faith : Random.IsFaithful μ.val) :
    μ.BooleanContinuity ↔ ∃ ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = μ.val := by
  refine ⟨fun h => ⟨h.extension,h.on_opens⟩,?_⟩
  rintro ⟨ρ,e⟩
  exact (boolean_iff_valuation _).mpr ⟨ρ,(cocontinuous_iff e).mp
    (cocontinuous_of_faithful e faith)⟩

theorem faithful_unique (faith : Random.IsFaithful μ.val) {τ : SigmaValuation (SigmaSublocale X)}
    (h : ρ.onOpens = μ.val) (k : τ.onOpens = μ.val) : ρ = τ :=
  SigmaValuation.ext fun Z => ((cocontinuous_iff h).mp (cocontinuous_of_faithful h faith) Z).trans
    (((cocontinuous_iff k).mp (cocontinuous_of_faithful k faith) Z).symm)

/-- Relative rarity detects exactly the nulls of a finite cocontinuous law. -/
theorem BooleanContinuity.zero_iff_rare (b : μ.BooleanContinuity) (A : SigmaSublocale X) :
    μ.price A = 0 ↔ Order.RareAt μ.carrier A := by
  refine ⟨zero_rare,fun r => ?_⟩
  obtain ⟨B,cov,t⟩ := supplement b.on_opens A
  rw [b.apply,full_iff.mpr (r B cov)] at t
  exact (ENNReal.add_left_inj (μ.ne_top _)).mp (t.trans (zero_add _).symm)

end SigmaValuation.FiniteLaw
end
