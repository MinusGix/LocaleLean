/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullStructure
import LocaleLean.Integration.ClosedDensity

/-! # Finite laws ordered by their increments

On a possibly non-fitted σ-frame, pointwise comparison on opens is
too weak to compare restrictions to the closed complements. We compare
increments on all nested pairs. Equivalently the difference must be
a positive law. This order also compares the congruences of equality
in measure. No faithfulness or basis hypothesis is used.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation

/-- Bundle the finiteness proof so that variable laws can be added,
compared by increments and restricted to successively finer tests. -/
structure FiniteLaw (X : Type*) [SigmaFrame X] where
  val : SigmaValuation X
  finite : val.IsFiniteValuation

namespace FiniteLaw
variable {X : Type*} [SigmaFrame X]

attribute [instance] finite
instance : CoeFun (FiniteLaw X) (fun _ => X → ℝ≥0∞) := ⟨fun ν => ν.val⟩

@[ext] theorem ext {μ ν : FiniteLaw X} (eq : ∀ u, μ u = ν u) : μ = ν := by
  obtain ⟨a,ha⟩ := μ
  obtain ⟨b,hb⟩ := ν
  have e : a = b := SigmaValuation.ext eq
  subst b
  rfl

theorem ne_top (μ : FiniteLaw X) (u : X) : μ u ≠ ∞ := μ.val.measure_ne_top u
@[simp] theorem bot (μ : FiniteLaw X) : μ ⊥ = 0 := μ.val.map_bot
theorem mono (μ : FiniteLaw X) : Monotone μ := μ.val.mono

instance : Zero (FiniteLaw X) := ⟨{
  val := {
    toFun _ := 0
    map_bot' := rfl
    monotone' := fun _ _ _ => le_rfl
    modular' := fun _ _ => rfl
    σcontinuous' := fun _ _ => by simp }
  finite := ⟨ENNReal.zero_ne_top⟩ }⟩

instance : Add (FiniteLaw X) :=
  ⟨fun μ ν => ⟨Random.sumLaw μ.val ν.val,inferInstance⟩⟩

@[simp] theorem zero_apply (u : X) : (0 : FiniteLaw X) u = 0 := rfl
@[simp] theorem add_apply (μ ν : FiniteLaw X) (u : X) : (μ + ν) u = μ u + ν u := rfl

instance : AddCommMonoid (FiniteLaw X) where
  zero_add a := ext fun u => zero_add (a u)
  add_zero a := ext fun u => add_zero (a u)
  add_assoc a b c := ext fun u => add_assoc (a u) (b u) (c u)
  add_comm a b := ext fun u => add_comm (a u) (b u)
  nsmul := nsmulRec

theorem cancel {μ ν ρ : FiniteLaw X} (h : μ + ρ = ν + ρ) : μ = ν :=
  ext fun u => (ENNReal.add_left_inj (ρ.ne_top u)).mp
    (congrArg (fun f : FiniteLaw X => f u) h)

instance : LE (FiniteLaw X) where
  le μ ν := ∀ ⦃a b : X⦄, a ≤ b → μ b + ν a ≤ ν b + μ a

variable {μ ν ρ : FiniteLaw X}

theorem increment (h : μ ≤ ν) {a b} (le : a ≤ b) : μ b + ν a ≤ ν b + μ a := h le

theorem eval_le (h : μ ≤ ν) (u : X) : μ u ≤ ν u := by
  simpa using increment h (bot_le : ⊥ ≤ u)

instance : PartialOrder (FiniteLaw X) where
  le_refl _ _ _ _ := le_rfl
  le_trans μ ν ρ h k a b l := by
    have t := add_le_add (increment h l) (increment k l)
    apply (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.mpr ⟨ν.ne_top a,ν.ne_top b⟩)).mp
    refine le_trans ?_ (t.trans ?_) <;> apply le_of_eq <;> ac_rfl
  le_antisymm _ _ h k := ext fun u => le_antisymm (eval_le h u) (eval_le k u)

instance : OrderBot (FiniteLaw X) where
  bot := 0
  bot_le μ _ _ l := by simpa using μ.mono l

theorem le_sum (μ ν : FiniteLaw X) : μ ≤ μ + ν := by
  intro a b h
  simp only [add_apply]
  rw [← add_assoc,add_right_comm (μ b) (μ a)]
  exact add_le_add_left (add_le_add_right (ν.mono h) _) _

theorem diff_mono (h : μ ≤ ν) {a b} (l : a ≤ b) :
    ν a - μ a ≤ ν b - μ b := by
  apply (ENNReal.add_le_add_iff_right
    (ENNReal.add_ne_top.mpr ⟨μ.ne_top a,μ.ne_top b⟩)).mp
  rw [← add_assoc,tsub_add_cancel_of_le (eval_le h _),
    add_comm (μ a),← add_assoc,tsub_add_cancel_of_le (eval_le h _),add_comm]
  exact increment h l


/-- A monotone difference of finite laws is a finite law. -/
def difference (h : μ ≤ ν) : FiniteLaw X where
  val := {
    toFun x := ν x - μ x
    map_bot' := by simp
    monotone' := fun _ _ l => diff_mono h l
    modular' := by
      intro a b
      have eq (x y : X) :
          ν x - μ x + (ν y - μ y) + (μ x + μ y) = ν x + ν y := by
        rw [add_add_add_comm,tsub_add_cancel_of_le (eval_le h _),
          tsub_add_cancel_of_le (eval_le h _)]
      apply (ENNReal.add_left_inj (ENNReal.add_ne_top.mpr ⟨μ.ne_top a,μ.ne_top b⟩)).mp
      rw [eq,μ.val.modular,ν.val.modular,eq]
    σcontinuous' := by
      intro f hf
      refine le_antisymm ?_ (_root_.iSup_le fun n => diff_mono h (le_σSup f n))
      rw [tsub_le_iff_right,ν.val.σcontinuous hf]
      apply _root_.iSup_le
      intro n
      exact (tsub_add_cancel_of_le (eval_le h (f n))).ge.trans
        (add_le_add (_root_.le_iSup (fun i => ν (f i) - μ (f i)) n) (μ.mono (le_σSup f n))) }
  finite := ⟨ne_top_of_le_ne_top (ν.ne_top ⊤) tsub_le_self⟩

theorem sum_diff (h : μ ≤ ν) : μ + difference h = ν :=
  ext fun x => add_tsub_cancel_of_le (eval_le h x)

theorem le_iff_exists : μ ≤ ν ↔ ∃ ρ, μ + ρ = ν :=
  ⟨fun h => ⟨_,sum_diff h⟩,by rintro ⟨ρ,rfl⟩; exact le_sum _ _⟩

theorem add_mono {σ : FiniteLaw X} (h : μ ≤ ν) (k : ρ ≤ σ) : μ + ρ ≤ ν + σ := by
  obtain ⟨a,rfl⟩ := le_iff_exists.mp h
  obtain ⟨b,rfl⟩ := le_iff_exists.mp k
  rw [add_add_add_comm μ a]
  exact le_sum _ _

/-- The carrier is the sublocale obtained by identifying opens equal
in measure, before any appeal to fittedness. -/
def carrier (μ : FiniteLaw X) : SigmaSublocale X :=
  μ.val.measureCongr (Random.fullMeasureFilter μ.val) (Random.fullMeasureFilter_lt_top μ.val)

theorem carrier_rel (μ : FiniteLaw X) (a b : X) :
    (μ.carrier).rel a b ↔ μ a = μ (a ⊓ b) ∧ μ b = μ (a ⊓ b) :=
  Random.fullMeasure_rel_iff μ.val a b

theorem carrier_le {Z : SigmaSublocale X} :
    μ.carrier ≤ Z ↔ ∀ a b, Z.rel a b → μ a = μ b := by
  constructor
  · intro h a b e
    obtain ⟨u,v⟩ := (μ.carrier_rel _ _).mp (h _ _ e)
    exact u.trans v.symm
  intro h a b e
  apply (μ.carrier_rel _ _).mpr
  refine ⟨h _ _ ?_,h _ _ ?_⟩
  · simpa using Z.inf_congr (Z.refl a) e
  simpa using Z.inf_congr (Z.symm e) (Z.refl b)

theorem carrier_mono (h : μ ≤ ν) : μ.carrier ≤ ν.carrier := by
  intro a b e
  obtain ⟨u,v⟩ := (ν.carrier_rel _ _).mp e
  have eq {x y} (l : y ≤ x) (eq : ν x = ν y) : μ x = μ y := by
    have l' := increment h l
    rw [eq,add_comm (ν y)] at l'
    exact le_antisymm ((ENNReal.add_le_add_iff_right (ν.ne_top _)).mp l') (μ.mono l)
  exact (μ.carrier_rel a b).mpr ⟨eq inf_le_left u,eq inf_le_right v⟩

theorem carrier_add (μ ν : FiniteLaw X) :
    (μ + ν).carrier = μ.carrier ⊔ ν.carrier := by
  refine le_antisymm (carrier_le.mpr fun a b e => ?_)
    (sup_le (carrier_mono (le_sum _ _)) (carrier_mono (by rw [add_comm]; exact le_sum _ _)))
  exact congrArg₂ (· + ·) (carrier_le.mp (le_sup_left : μ.carrier ≤ μ.carrier ⊔ ν.carrier) a b e)
    (carrier_le.mp (le_sup_right : ν.carrier ≤ μ.carrier ⊔ ν.carrier) a b e)

theorem eq_zero_of_carrier (h : μ.carrier = ⊥) : μ = 0 := by
  apply ext
  intro a
  rw [zero_apply,← μ.bot]
  exact carrier_le.mp h.le a ⊥ trivial

theorem eq_zero_of_top (h : μ ⊤ = 0) : μ = 0 :=
  ext fun _ => nonpos_iff_eq_zero.mp ((μ.mono le_top).trans h.le)

section Filtered

variable {ι : Type*} [Nonempty ι] {f : ι → FiniteLaw X}

omit [Nonempty ι] in
theorem inf_increment (d : Directed (· ≥ ·) f) (j : ι) {a b : X} (l : a ≤ b) :
    (⨅ i, f i b) + f j a ≤ f j b + ⨅ i, f i a := by
  rw [ENNReal.add_iInf]
  refine le_iInf fun i => ?_
  obtain ⟨k,ki,kj⟩ := d i j
  exact (add_le_add_left (iInf_le (fun i => f i b) k) _).trans
    ((increment kj l).trans (add_le_add_right (eval_le ki a) _))

omit [Nonempty ι] in
theorem inf_pair (d : Directed (· ≥ ·) f) (a b : X) :
    (⨅ i, f i a) + (⨅ i, f i b) = ⨅ i, f i a + f i b := by
  apply ENNReal.iInf_add_iInf
  intro i j
  obtain ⟨k,ki,kj⟩ := d i j
  exact ⟨k,add_le_add (eval_le ki _) (eval_le kj _)⟩

/-- Filtered infima are pointwise. To exchange the infimum and an
increasing σ-join, compare increments to a single member. -/
def filtered (f : ι → FiniteLaw X) (d : Directed (· ≥ ·) f) : FiniteLaw X where
  val := {
    toFun x := ⨅ i, f i x
    map_bot' := by simp
    monotone' := fun _ _ l => iInf_mono fun i => (f i).mono l
    modular' := by
      intro a b
      rw [inf_pair d,inf_pair d]
      exact iInf_congr fun i => (f i).val.modular _ _
    σcontinuous' := by
      intro u h
      refine le_antisymm ?_ (_root_.iSup_le fun n => iInf_mono fun i =>
        (f i).mono (le_σSup u n))
      let j := Classical.arbitrary ι
      apply (ENNReal.add_le_add_iff_right ((f j).ne_top (σSup u))).mp
      rw [add_comm (⨆ n, ⨅ i, f i (u n)),(f j).val.σcontinuous h,ENNReal.add_iSup]
      apply _root_.iSup_le
      intro n
      rw [← (f j).val.σcontinuous h]
      exact (inf_increment d j (le_σSup u n)).trans
        (add_le_add_right (_root_.le_iSup (fun k => ⨅ i, f i (u k)) n) _) }
  finite := ⟨ne_top_of_le_ne_top ((f (Classical.arbitrary ι)).ne_top ⊤)
    (iInf_le (fun i => f i ⊤) _)⟩

theorem filtered_apply (d : Directed (· ≥ ·) f) (a : X) :
    filtered f d a = ⨅ i, f i a := rfl

theorem filtered_le (d : Directed (· ≥ ·) f) (i : ι) : filtered f d ≤ f i :=
  fun _ _ le => inf_increment d i le

theorem le_filtered (d : Directed (· ≥ ·) f) (h : ∀ i, μ ≤ f i) : μ ≤ filtered f d := by
  intro a b l
  rw [filtered_apply,filtered_apply,ENNReal.add_iInf,ENNReal.iInf_add]
  exact iInf_mono fun i => increment (h i) l

end Filtered
end FiniteLaw
end SigmaValuation
end
