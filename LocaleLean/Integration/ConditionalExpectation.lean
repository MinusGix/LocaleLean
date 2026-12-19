/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Observation

/-! # Conditional expectation on finite observations

Average each cell separately. The resulting operator is a contractive
linear projection, characterized by its table and its integral on every
observable event. Both tower identities follow by refinement.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.Observation
open SignedLayer SigmaValuation
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {P Q R : Observation μ}

def Decides (P : Observation μ) (U : X) : Prop :=
  ∀ i, P.cell i ≤ U ∨ Disjoint (P.cell i) U

/-- The finer observation comes first. -/
def Refines (P Q : Observation μ) : Prop :=
  ∀ i, ∃ j, P.cell i ≤ Q.cell j

omit [IsFiniteValuation μ] in
theorem self_refines (P : Observation μ) : P.Refines P := fun i => ⟨i, le_rfl⟩

omit [IsFiniteValuation μ] in
theorem Refines.trans (h : P.Refines Q) (k : Q.Refines R) : P.Refines R := by
  intro i
  obtain ⟨j, hj⟩ := h i
  obtain ⟨r, hr⟩ := k j
  exact ⟨r, hj.trans hr⟩

omit [IsFiniteValuation μ] in
theorem Refines.decides (h : P.Refines Q) (j : Q.Index) : P.Decides (Q.cell j) := by
  intro i
  obtain ⟨k, hk⟩ := h i
  by_cases e : k = j
  · exact Or.inl (e ▸ hk)
  · exact Or.inr ((Q.disjoint e).mono_left hk)

omit [IsFiniteValuation μ] in
theorem Decides.mono {U : X} (h : Q.Decides U) (e : P.Refines Q) : P.Decides U := by
  intro i
  obtain ⟨j, hj⟩ := e i
  exact (h j).imp (hj.trans ·) (fun d => d.mono_left hj)

omit [IsFiniteValuation μ] in
theorem Decides.sup {U V : X} (h : P.Decides U) (e : P.Decides V) : P.Decides (U ⊔ V) := by
  intro i
  rcases h i with a | a
  · exact Or.inl (a.trans le_sup_left)
  rcases e i with b | b
  · exact Or.inl (b.trans le_sup_right)
  exact Or.inr (a.sup_right b)

def average (P : Observation μ) (s : L¹ₗ μ) : L¹ₗ μ := P.table (P.quote s)

theorem norm_average (P : Observation μ) (s : L¹ₗ μ) :
    ‖P.average s‖ = ∑ i, |s.integralOn (P.cell i)| := by
  rw [average, norm_table]
  apply Finset.sum_congr rfl
  intro i _
  rw [← P.quote_mul s i, abs_mul, abs_of_pos (P.weight_pos i)]

theorem norm_average_le (P : Observation μ) (s : L¹ₗ μ) : ‖P.average s‖ ≤ ‖s‖ :=
  (P.norm_average s).le.trans (P.sum_abs_le s)

/-- Conditional expectation onto the real-valued tables on P. -/
def condExp (P : Observation μ) : L¹ₗ μ →L[ℝ] L¹ₗ μ :=
  LinearMap.mkContinuous
    { toFun := P.average
      map_add' := by
        intro s t
        simp only [average, quote, integralOn_add, add_div, table, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r s
        simp only [average, quote, integralOn_smul, mul_div_assoc, table, RingHom.id_apply,
          mul_smul, Finset.smul_sum] }
    1 (fun s => by rw [one_mul]; exact P.norm_average_le s)

theorem condExp_apply (P : Observation μ) (s : L¹ₗ μ) :
    P.condExp s = P.table (P.quote s) := rfl

theorem norm_condExp_le (P : Observation μ) (s : L¹ₗ μ) : ‖P.condExp s‖ ≤ ‖s‖ :=
  P.norm_average_le s

@[simp] theorem quote_condExp (P : Observation μ) (s : L¹ₗ μ) :
    P.quote (P.condExp s) = P.quote s := P.quote_table _

@[simp] theorem condExp_table (P : Observation μ) (a : P.Index → ℝ) :
    P.condExp (P.table a) = P.table a := by rw [condExp_apply, quote_table]

@[simp] theorem condExp_condExp (P : Observation μ) (s : L¹ₗ μ) :
    P.condExp (P.condExp s) = P.condExp s := P.condExp_table _

theorem on_cell (P : Observation μ) (s : L¹ₗ μ) (i : P.Index) :
    (P.condExp s).integralOn (P.cell i) = s.integralOn (P.cell i) := by
  rw [← P.quote_mul, quote_condExp, quote_mul]

theorem integralOn_condExp (P : Observation μ) (s : L¹ₗ μ) {U : X} (h : P.Decides U) :
    (P.condExp s).integralOn U = s.integralOn U := by
  rw [← P.sum_cells (P.condExp s), ← P.sum_cells s]
  apply Finset.sum_congr rfl
  intro i _
  rcases h i with hi | hi
  · rw [inf_eq_left.mpr hi, on_cell]
  · rw [hi.eq_bot]
    have z (t : L¹ₗ μ) : t.integralOn ⊥ = 0 := by
      induction t using Quotient.inductionOn with
      | _ p => change p.integralOn ⊥ = 0; simp [IntegrablePair.integralOn]
    rw [z, z]

@[simp] theorem integral_condExp (P : Observation μ) (s : L¹ₗ μ) :
    (P.condExp s).integral = s.integral :=
  P.integralOn_condExp s (fun _ => Or.inl le_top)

theorem unique (P : Observation μ) (s t : L¹ₗ μ) (ht : P.condExp t = t)
    (he : ∀ i, t.integralOn (P.cell i) = s.integralOn (P.cell i)) : P.condExp s = t := by
  have e : P.quote s = P.quote t := by funext i; rw [quote, quote, he]
  exact (congrArg P.table e).trans ht

variable (h : P.Refines Q)

def Refines.parent (h : P.Refines Q) (i : P.Index) : Q.Index := (h i).choose

omit [IsFiniteValuation μ] in
theorem Refines.le_parent (h : P.Refines Q) (i : P.Index) :
    P.cell i ≤ Q.cell (h.parent i) := (h i).choose_spec

theorem Refines.quote_table (h : P.Refines Q) (a : Q.Index → ℝ) (i : P.Index) :
    P.quote (Q.table a) i = a (h.parent i) := by
  rw [quote, Q.table_on a _ (h.le_parent i)]
  exact mul_div_cancel_right₀ _ (P.weight_pos i).ne'

theorem Refines.table (h : P.Refines Q) (a : Q.Index → ℝ) :
    P.table (fun i => a (h.parent i)) = Q.table a := by
  ext U
  rw [P.integralOn_table, ← P.sum_cells (Q.table a)]
  exact Finset.sum_congr rfl fun i _ =>
    (Q.table_on a _ (inf_le_left.trans (h.le_parent i))).symm

theorem Refines.fine_coarse (h : P.Refines Q) (s : L¹ₗ μ) :
    P.condExp (Q.condExp s) = Q.condExp s := by
  rw [Q.condExp_apply, P.condExp_apply, funext (h.quote_table _), h.table]

theorem Refines.coarse_fine (h : P.Refines Q) (s : L¹ₗ μ) :
    Q.condExp (P.condExp s) = Q.condExp s := by
  rw [Q.condExp_apply, Q.condExp_apply]
  congr 1
  funext j
  rw [quote, quote, P.integralOn_condExp s (h.decides j)]

omit [IsFiniteValuation μ] in
/-- Transfer a coarse bet against an arbitrary signed class to the
finer cells. This is the finite conditional-expectation identity. -/
theorem Refines.transfer (h : P.Refines Q) (s : L¹ₗ μ) (a : Q.Index → ℝ) :
    ∑ i, a (h.parent i) * s.integralOn (P.cell i) =
      ∑ j, a j * s.integralOn (Q.cell j) := by
  classical
  conv_rhs => arg 2; ext j; rw [← P.sum_cells s, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Q.Index))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (h.parent i)]
  · rw [inf_eq_left.mpr (h.le_parent i)]
  · intro j _ hj
    rw [((Q.disjoint hj.symm).mono_left (h.le_parent i)).eq_bot]
    induction s using Quotient.inductionOn with
    | _ p => change a j * p.integralOn ⊥ = 0; simp [IntegrablePair.integralOn]
  · simp

end
end LocaleLean.Integration.Observation
