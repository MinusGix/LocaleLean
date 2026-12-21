/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CalibrationCardinal

/-! # Least and greatest classes of faithful laws

Among all faithful finite laws, a least absolute-continuity class
is precisely a faithful law admitting an extension. A greatest class
is precisely a control law. Universal extension means these agree.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}

theorem AC.carrier_le (h : ν.AC μ) : ν.carrier ≤ μ.carrier := by
  obtain ⟨f,m,k⟩ := h.series
  rw [(IsSeries.of_prices k).carrier_eq]
  exact iSup_le fun i => carrier_mono (m i).le

theorem ac_of_carrier (b : (μ + ν).BooleanContinuity) (l : ν.carrier ≤ μ.carrier) :
    ν.AC μ := by
  intro A z
  have t := zero_rare z
  have w := b.zero_iff_rare A
  rw [carrier_add,sup_eq_left.mpr l,price_add,add_eq_zero] at w
  exact (w.mpr t).2

theorem ac_iff_carrier (u : UniversalExtension X) :
    ν.AC μ ↔ ν.carrier ≤ μ.carrier :=
  ⟨AC.carrier_le,ac_of_carrier (u _)⟩

/-- The part outside A. The operation exists without complements. -/
def outside (μ : FiniteLaw X) (A : SigmaSublocale X) := difference (μ.part_le A)

theorem part_outside (μ : FiniteLaw X) (A) : μ.part A + μ.outside A = μ :=
  sum_diff (μ.part_le A)

theorem price_outside (μ : FiniteLaw X) (A) : (μ.outside A).price A = 0 := by
  rw [outside,price_sub,price_part,inf_idem,tsub_self]

theorem outside_le (μ : FiniteLaw X) (A) : μ.outside A ≤ μ :=
  le_iff_exists.mpr ⟨_,(add_comm _ _).trans (part_outside μ A)⟩

theorem outside_carrier (r : Order.RareAt μ.carrier A) :
    (μ.outside A).carrier = μ.carrier := by
  refine le_antisymm (carrier_mono (μ.outside_le A)) (r _ ?_)
  exact (congrArg carrier (μ.part_outside A)).ge.trans
    ((carrier_add _ _).le.trans (sup_le_sup_right (μ.part_carrier A) _))

def Common (ν : FiniteLaw X) :=
  ∀ μ : FiniteLaw X, Random.IsFaithful μ.val → ν.AC μ

theorem common_of_rare (h : ∀ A, Order.IsRare A → ν.price A = 0) : ν.Common := by
  intro μ f A z
  have t := zero_rare z
  rw [μ.carrier_top.mpr f] at t
  exact h _ t

theorem faithful_outside (f : Random.IsFaithful μ.val) (r : Order.IsRare A) :
    Random.IsFaithful (μ.outside A).val :=
  (carrier_top _).mp ((outside_carrier (by rw [μ.carrier_top.mpr f]; exact r)).trans
    (μ.carrier_top.mpr f))

/-- The union of the Boolean zero ideals of the faithful finite laws. -/
theorem rare_iff_faithful_zero (f : Random.IsFaithful μ.val) :
    Order.IsRare A ↔ ∃ ρ : FiniteLaw X, Random.IsFaithful ρ.val ∧ ρ.price A = 0 := by
  refine ⟨fun r => ⟨_,faithful_outside f r,μ.price_outside _⟩,?_⟩
  rintro ⟨ρ,k,z⟩
  have t := zero_rare z
  rwa [ρ.carrier_top.mpr k] at t

theorem common_iff (f : Random.IsFaithful μ.val) :
    ν.Common ↔ ∀ A, Order.IsRare A → ν.price A = 0 := by
  refine ⟨fun k A r => ?_,common_of_rare⟩
  exact k _ (faithful_outside f r) A (μ.price_outside _)

theorem Common.boolean (f : Random.IsFaithful μ.val) (h : ν.Common) :
    ν.BooleanContinuity :=
  ν.boolean_of_rare ((common_iff f).mp h)

theorem least_iff (f : Random.IsFaithful μ.val) :
    μ.Common ↔ μ.BooleanContinuity := (common_iff f).trans (μ.faithful_iff_rare f).symm

theorem least_iff_extension (f : Random.IsFaithful μ.val) :
    μ.Common ↔ ∃ ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = μ.val :=
  (least_iff f).trans (faithful_iff_extension f)

theorem greatest_iff (f : Random.IsFaithful μ.val) :
    (∀ ν : FiniteLaw X, Random.IsFaithful ν.val → ν.AC μ) ↔ μ.Controls := by
  refine ⟨fun h ν => ?_,fun h ν _ => h ν⟩
  have k : Random.IsFaithful (μ + ν).val := by
    rw [← carrier_top,carrier_add,μ.carrier_top.mpr f,top_sup_eq]
  exact (AC.of_le (show ν ≤ μ + ν by rw [add_comm]; exact le_sum _ _)).trans (h _ k)

theorem Controls.faithful (h : ν.Controls) (f : Random.IsFaithful μ.val) :
    Random.IsFaithful ν.val :=
  (ν.carrier_top).mp (top_unique ((μ.carrier_top.mpr f).ge.trans (h μ).carrier_le))

theorem universal_iff_faithful_ac (f : Random.IsFaithful μ.val) :
    UniversalExtension X ↔ ∀ ν : FiniteLaw X, Random.IsFaithful ν.val → ν.Common := by
  refine ⟨fun h _ g => (least_iff g).mpr (h _),fun h ν => ?_⟩
  have k : Random.IsFaithful (μ + ν).val := by
    rw [← carrier_top,carrier_add,μ.carrier_top.mpr f,top_sup_eq]
  exact ((boolean_add_iff _ _).mp ((least_iff k).mp (h _ k))).2

theorem universal_iff_controls (f : Random.IsFaithful μ.val) :
    UniversalExtension X ↔ ∀ ν : FiniteLaw X, Random.IsFaithful ν.val → ν.Controls :=
  ⟨fun h _ g => Controls.of_universal g h,fun h =>
    (universal_iff_faithful_ac f).mpr fun ν _ ρ g => h ρ g ν⟩

theorem universal_iff_carrier (f : Random.IsFaithful μ.val) :
    UniversalExtension X ↔ ∀ ν ρ : FiniteLaw X, ν.AC ρ ↔ ν.carrier ≤ ρ.carrier := by
  refine ⟨fun h _ _ => ac_iff_carrier h,fun k => (universal_iff_controls f).mpr ?_⟩
  exact fun _ g _ => (k _ _).mpr (by rw [(carrier_top _).mpr g]; exact le_top)

end SigmaValuation.FiniteLaw
end
