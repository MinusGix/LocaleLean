/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandPartitions

/-! # Reconstructing regions from an abstract Boolean algebra with a marked subset

An ideal is required to contain a disjoint countable join only when
every partial join in the ambient event algebra is marked. The formula
uses just the ordered pair (B,M). With separating probabilities it is
exact precisely under reflection of partitions.
-/

open LocaleLean.Integration
namespace Order
variable {B : Type*} [CompleteBooleanAlgebra B]

structure IsEventIdeal (M I : Set B) : Prop where
  sub : I ⊆ M
  lower : ∀ ⦃x y⦄, x ∈ M → y ∈ I → x ≤ y → x ∈ I
  bot : ⊥ ∈ I
  join : ∀ w : ℕ → B, (∀ i, w i ∈ I) → (Pairwise fun i j => Disjoint (w i) (w j)) →
    (∀ S, partialJoin w S ∈ M) → iSup w ∈ I

abbrev EventIdeal (M : Set B) := {I : Set B // IsEventIdeal M I}

end Order

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open LocaleLean.Integration Order
namespace Band
variable {Y : Type*} [SigmaFrame Y] {a b : Clopen (SigmaSublocale X)}
  {g : CompleteLatticeHom (Band Y) (Band X)}

/-- Complemented regions avoided by A, viewed as marked events. -/
def trace (A : SigmaSublocale X) := mark X '' avoided A

theorem mem_trace (s : Separates X) : mark X a ∈ trace A ↔ A ≤ a.compl :=
  ⟨by
    rintro ⟨c,h,e⟩
    exact show A ≤ a.compl from mark_injective s e ▸ (show A ≤ c.compl from h),
    fun h => Set.mem_image_of_mem _ h⟩

theorem trace_le (s : Separates X) : trace B ⊆ trace A ↔ A ≤ B := by
  refine ⟨fun k => ?_,fun l => Set.image_mono (avoided_antitone l)⟩
  rw [← avoidAll_avoided (basis_regions X) B]
  exact le_avoidAll.mpr fun _ m => (mem_trace s).mp (k (Set.mem_image_of_mem _ m))

theorem trace_ideal (s : Separates X) (r : ReflectsPartitions X) (A : SigmaSublocale X) :
    IsEventIdeal (marks X) (trace A) := by
  refine ⟨Set.image_subset_range _ _,?_,?_,?_⟩
  · rintro _ _ ⟨c,rfl⟩ ⟨d,m,rfl⟩ h
    exact (mem_trace s).mpr (avoided_lower A ((mark_le s).mp h) m)
  · exact ⟨⊥,show A ≤ (⊥ : Clopen (SigmaSublocale X)).compl from le_top,
      BotHomClass.map_bot _⟩
  intro w t d g
  choose c m e using t
  obtain ⟨a,h⟩ := g Set.univ
  have h' : mark X a = iSup w := by simpa only [partialJoin,Set.mem_univ,iSup_true] using h
  have p : PartitionSum c a := by
    refine ⟨?_,?_,fun S => ?_⟩
    · intro i j n
      rw [disjoint_iff]
      apply mark_injective s
      rw [map_inf,BotHomClass.map_bot,e,e,(d n).eq_bot]
    · rw [← Set.image_univ]
      exact mark_lub s (w := c) (by simp only [e,Set.mem_univ,iSup_true,h'])
    obtain ⟨v,k⟩ := g S
    exact ⟨v,mark_lub s (w := c) (by simp only [e]; exact k)⟩
  exact ⟨a,(r p (by simp only [e,h']) A).mpr m,h'⟩

theorem reflection_of_traces (s : Separates X)
    (k : ∀ A : SigmaSublocale X, IsEventIdeal (marks X) (trace A)) : ReflectsPartitions X := by
  intro w a p e Y
  refine ⟨fun l i => l.trans (show aᶜ ≤ (w i)ᶜ from
    compl_le_compl_iff_le.mpr (p.lub.1 (Set.mem_range_self i))),fun m => ?_⟩
  apply (mem_trace s).mp
  rw [e]
  exact (k Y).join (mark X ∘ w) (fun i => (mem_trace s).mpr (m i))
    (fun _ _ n => (p.pair n).map _) (p.partial_image e)

theorem trace_realized (I : EventIdeal (marks X)) :
    trace (avoidAll (mark X ⁻¹' I.val)) = I.val := by
  let J := mark X ⁻¹' I.val
  have h : avoided (avoidAll J) = J := by
    apply avoided_avoidAll SigmaSublocale.countableMeets_bot
    · exact fun c d l g => I.property.lower (Set.mem_range_self _)
        (show mark X c ∈ I.val from g) (OrderHomClass.mono _ l)
    · change mark X ⊥ ∈ I.val
      rw [BotHomClass.map_bot]
      exact I.property.bot
    intro w a p k m
    change mark X a ∈ I.val
    rw [mark_cover k]
    exact I.property.join (mark X ∘ w) m (fun _ _ n => (p n).map _)
      ((k.partition p).partial_image (mark_cover k))
  unfold trace
  rw [h]
  exact Set.image_preimage_eq_of_subset I.property.sub

def recover (s : Separates X) (r : ReflectsPartitions X) :
    SigmaSublocale X ≃o (EventIdeal (marks X))ᵒᵈ where
  toFun A := OrderDual.toDual ⟨trace A,trace_ideal s r A⟩
  invFun I := avoidAll (mark X ⁻¹' (OrderDual.ofDual I).val)
  left_inv A := by
    have t : mark X ⁻¹' trace A = avoided A := Set.ext fun _ => mem_trace s
    change avoidAll (mark X ⁻¹' trace A) = _
    rw [t,avoidAll_avoided (basis_regions X)]
  right_inv I := congrArg OrderDual.toDual (Subtype.ext (trace_realized (OrderDual.ofDual I)))
  map_rel_iff' := trace_le s

end Band
end SigmaValuation.FiniteLaw
end
