/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BilateralShift

/-! # Reading the observable family from an orbit of tests

Take both answers to each binary question, finite intersections and
countable joins. The only operations used are those of the order.
-/

namespace Order
variable {D E : Type*} [CompleteLattice D] [CompleteLattice E]

inductive CoordinateOpen (b : ℤ → D) : D → Prop
  | bot : CoordinateOpen b ⊥
  | top : CoordinateOpen b ⊤
  | yes (i : ℤ) : CoordinateOpen b (b i)
  | no (i : ℤ) {v : D} (c : IsCompl (b i) v) : CoordinateOpen b v
  | inf {x y : D} : CoordinateOpen b x → CoordinateOpen b y → CoordinateOpen b (x ⊓ y)
  | join (f : ℕ → D) : (∀ n, CoordinateOpen b (f n)) → CoordinateOpen b (⨆ n, f n)

theorem CoordinateOpen.map {b : ℤ → D} {x : D} (h : CoordinateOpen b x) (e : D ≃o E) :
    CoordinateOpen (e ∘ b) (e x) := by
  induction h with
  | bot => rw [e.map_bot]; exact .bot
  | top => rw [e.map_top]; exact .top
  | yes i => exact .yes i
  | no i c => exact .no i (e.isCompl_iff.mp c)
  | inf _ _ a b => rw [e.map_inf]; exact a.inf b
  | join f _ a => rw [e.map_iSup]; exact .join _ a

theorem coordinateOpen_map_iff {b : ℤ → D} {x : D} (e : D ≃o E) :
    CoordinateOpen (e ∘ b) (e x) ↔ CoordinateOpen b x := by
  refine ⟨fun k => ?_,fun h => h.map e⟩
  have h := k.map e.symm
  rwa [show (⇑e.symm ∘ ⇑e ∘ b) = b from funext fun _ => e.symm_apply_apply _,
    e.symm_apply_apply] at h

end Order

open Order SigmaValuation SigmaSublocale SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm Toggle
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation
namespace Coordinates
local notation "Ω" => (ℕ → Bool)

private theorem yes (i : ℕ) : CoordinateOpen test (openSub (bit i)) := by
  obtain ⟨j,rfl⟩ := index.surjective i
  exact .yes j

private theorem single (i : ℕ) (w : Ω) :
    CoordinateOpen test (openSub (randomMap (cylinder {i} w).elt)) := by
  cases h : w i with
  | true =>
    have e : randomMap (cylinder {i} w).elt = bit i := by
      apply congrArg randomMap
      ext x
      simp [h]
    rw [e]
    exact yes i
  | false =>
    have c : IsCompl (bit i) (randomMap (cylinder {i} w).elt) := by
      apply IsCompl.of_eq
      · unfold bit
        rw [← randomMap.map_inf,← randomMap.map_bot]
        apply congrArg randomMap
        ext x
        simp [h]
      unfold bit
      rw [← randomMap.map_sup,← randomMap.map_top]
      apply congrArg randomMap
      ext x
      cases k : x i <;> simp [k,h]
    obtain ⟨j,rfl⟩ := index.surjective i
    apply CoordinateOpen.no j
    rw [openSub_eq_closedSub c.symm]
    exact openSub_isCompl_closedSub _

theorem cylinder_test (s : Finset ℕ) (w : Ω) :
    CoordinateOpen test (openSub (randomMap (cylinder s w).elt)) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : (cylinder ∅ w).elt = ⊤ := by ext x; simp
    rw [e,randomMap.map_top,openSub_top]
    exact .top
  | @insert i s _ ih =>
    have e : (cylinder (insert i s) w).elt = (cylinder {i} w).elt ⊓ (cylinder s w).elt := by
      ext x
      simp
    rw [e,randomMap.map_inf,openSub_inf]
    exact (single i w).inf ih

theorem coordinate_iff (A : L) : CoordinateOpen test A ↔ A ∈ Set.range openSub := by
  constructor
  · intro k
    induction k with
    | bot => exact ⟨_,openSub_bot⟩
    | top => exact ⟨_,openSub_top⟩
    | yes i => exact ⟨_,rfl⟩
    | no i c =>
      have r := bit_split Set.univ (index i) (Set.mem_univ _)
      exact ⟨_,(openSub_eq_closedSub r.symm).trans ((openSub_isCompl_closedSub _).right_unique c)⟩
    | inf _ _ a b =>
      obtain ⟨x,rfl⟩ := a
      obtain ⟨y,rfl⟩ := b
      exact ⟨_,openSub_inf x y⟩
    | join f _ m =>
      choose x e using m
      refine ⟨σSup x,?_⟩
      rw [openSub_σSup,SigmaSublocale.iSup_eq_sSup]
      exact iSup_congr e
  rintro ⟨x,rfl⟩
  obtain ⟨C,rfl,t⟩ := random_prefix_cover x
  rw [openSub_σSup,SigmaSublocale.iSup_eq_sSup]
  apply CoordinateOpen.join (fun i => openSub (C i).elt)
  intro i
  rcases t i with z | ⟨n,w,e⟩
  · rw [z,show (⊥ : Clopen X).elt = ⊥ from rfl,openSub_bot]
    exact .bot
  rw [e]
  exact cylinder_test _ _

end Coordinates
end CantorSpace.NullPieces
end
