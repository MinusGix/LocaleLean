/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.BinaryMinima

/-! # Explicit parameters for the minimal solutions of a binary menu

For each answer take its old certificates and the region where it is
the only correct answer. What remains may be divided arbitrarily
between the two sides. This parametrizes every minimal observer
exactly once.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw ReportFamily
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "I" => oldInterior μ fit

namespace Allocation

variable {D F G E A C U V W : Hull μ fit} {S T : Observer μ fit}

def outside (F : H) := ((hull_boolean fit).exists_isCompl F).choose

theorem comp (F : H) : IsCompl F (outside F) :=
  ((hull_boolean fit).exists_isCompl F).choose_spec

/-- Forced in the first member of any covering pair of maximal certificates. -/
def required (A C : H) := (I).box A ⊔ outside C

/-- The part of the overlap where neither old answer is certified. -/
def free (A C : H) := outside (required A C ⊔ required C A)

theorem free_symm (A C : H) : free A C = free C A := by
  rw [free, free, sup_comm]

theorem free_comp (A C : H) : IsCompl (required A C ⊔ required C A) (free A C) := comp _

theorem required_le (cov : A ⊔ C = ⊤) : required A C ≤ A :=
  sup_le ((I).le _) ((comp C).right_le_iff.mpr (codisjoint_iff.mpr cov))

theorem bound (p : Allocation A C U V) : required A C ≤ U := by
  have cov : U ⊔ C = ⊤ := top_unique (p.cover.ge.trans (sup_le_sup_left p.right _))
  exact sup_le p.old_left ((comp C).right_le_iff.mpr (codisjoint_iff.mpr cov))

theorem free_avoids (A C : H) : Disjoint (free A C) (required A C) :=
  (free_comp _ _).symm.disjoint.mono_right le_sup_left

theorem free_le (A C : H) : free A C ≤ A ⊓ C :=
  le_inf ((comp A).disjoint_right_iff.mp
    ((free_comp A C).symm.disjoint.mono_right (le_sup_right.trans le_sup_right)))
    ((comp C).disjoint_right_iff.mp
    ((free_comp A C).symm.disjoint.mono_right (le_sup_right.trans le_sup_left)))

theorem free_eq_bot_iff (A C : H) :
    free A C = ⊥ ↔ A ⊓ C ≤ (I).box A ⊔ (I).box C := by
  constructor
  · intro eq
    have cov := (free_comp A C).sup_eq_top
    rw [eq, sup_bot_eq] at cov
    refine (inf_top_eq (A ⊓ C)).ge.trans ?_
    rw [← cov, inf_sup_left, required, required, inf_sup_left, inf_sup_left]
    have a := (comp A).disjoint.mono_left (show A ⊓ C ≤ A from inf_le_left)
    have c := (comp C).disjoint.mono_left (show A ⊓ C ≤ C from inf_le_right)
    rw [disjoint_iff.mp a, disjoint_iff.mp c, sup_bot_eq, sup_bot_eq]
    exact sup_le_sup inf_le_right inf_le_right
  intro le
  exact (free_comp A C).symm.disjoint.eq_bot_of_le
    ((free_le _ _).trans (le.trans (sup_le_sup le_sup_left le_sup_left)))

theorem required_overlap (cov : A ⊔ C = ⊤) :
    required A C ⊓ required C A ≤ (I).box A ⊓ (I).box C := by
  have a := required_le cov
  have c := required_le ((sup_comm _ _).trans cov)
  exact le_inf
    (Disjoint.left_le_of_le_sup_right inf_le_left
      ((comp C).disjoint.mono_left (inf_le_right.trans c)))
    (Disjoint.left_le_of_le_sup_right inf_le_right
      ((comp A).disjoint.mono_left (inf_le_left.trans a)))

theorem of_split (cov : A ⊔ C = ⊤) (left : E ≤ free A C) (right : F ≤ free A C)
    (dis : Disjoint E F) (full : E ⊔ F = free A C) :
    Allocation A C (required A C ⊔ E) (required C A ⊔ F) := by
  refine ⟨?_, sup_le (required_le cov) (left.trans ((free_le _ _).trans inf_le_left)),
    sup_le (required_le ((sup_comm _ _).trans cov))
      (right.trans ((free_le _ _).trans inf_le_right)),
    le_sup_left.trans le_sup_left, le_sup_left.trans le_sup_left, ?_⟩
  · rw [sup_sup_sup_comm, full]
    exact (free_comp _ _).sup_eq_top
  have a : Disjoint E (required C A) :=
    (free_comp A C).symm.disjoint.mono left le_sup_right
  have c : Disjoint (required A C) F := (free_avoids A C).symm.mono_right right
  rw [inf_sup_right, inf_sup_left, inf_sup_left, disjoint_iff.mp c, disjoint_iff.mp a,
    disjoint_iff.mp dis, sup_bot_eq, sup_bot_eq, sup_bot_eq]
  exact required_overlap cov

theorem decompose (p : Allocation A C U V) :
    required A C ⊔ (U ⊓ free A C) = U := by
  refine le_antisymm (sup_le p.bound inf_le_left) ?_
  rw [sup_inf_left]
  refine le_inf le_sup_right ((free_comp _ _).le_sup_right_iff_inf_left_le.mpr ?_)
  rw [inf_sup_left]
  exact sup_le inf_le_right (((inf_le_inf_left U p.swap.bound).trans p.overlap).trans
    (inf_le_left.trans le_sup_left))

theorem right_le (p : Allocation A C U V) (q : Allocation A C U W) : V ≤ W := by
  refine (inf_top_eq V).ge.trans ?_
  rw [← q.cover, inf_sup_left, inf_comm V U]
  exact sup_le (p.overlap.trans (inf_le_right.trans q.old_right)) inf_le_right

theorem divide (cov : A ⊔ C = ⊤) (E : Set.Iic (free A C)) :
    Allocation A C (required A C ⊔ E.val)
      (required C A ⊔ (free A C ⊓ outside E.val)) := by
  apply of_split cov E.property inf_le_left
  · exact (comp _).disjoint.mono_right inf_le_right
  rw [sup_inf_left, (comp _).sup_eq_top, inf_top_eq, sup_eq_right.mpr E.property]

def assign (cov : A ⊔ C = ⊤) (E : Set.Iic (free A C)) :
    {S : Observer μ fit // minimalFor (binaryMenu A C) S} :=
  ⟨⟨_, (divide cov E).fitted⟩, (divide cov E).minimal rfl⟩

theorem bijective (cov : A ⊔ C = ⊤) : Function.Bijective (assign cov) := by
  constructor
  · intro E F eq
    have same := (divide cov E).unique (divide cov F) (congrArg (fun R => R.val.val) eq)
    have rel (D : Set.Iic (free A C)) : (required A C ⊔ D.val) ⊓ free A C = D.val := by
      rw [inf_sup_right, disjoint_iff.mp (free_avoids A C).symm, bot_sup_eq,
        inf_eq_left.mpr D.property]
    exact Subtype.ext ((rel E).symm.trans
      ((congrArg (· ⊓ free A C) same.1).trans (rel F)))
  rintro ⟨T, m⟩
  obtain ⟨U, V, p, eq⟩ := minimal_binary_iff.mp m
  let D : Set.Iic (free A C) := ⟨U ⊓ free A C, Set.mem_Iic.mpr inf_le_right⟩
  have e : required A C ⊔ D.val = U := p.decompose
  have q := divide cov D
  rw [e] at q
  have r := le_antisymm (q.right_le p) (p.right_le q)
  refine ⟨D, Subtype.ext (Subtype.ext ?_)⟩
  change traces J (either (required A C ⊔ D.val)
    (required C A ⊔ (free A C ⊓ outside D.val))) = T.val
  rw [e, r, eq]

/-- All minimal solutions, with no regularity or basis needed. -/
def minima (cov : A ⊔ C = ⊤) :
    Set.Iic (free A C) ≃ {S : Observer μ fit // minimalFor (binaryMenu A C) S} :=
  Equiv.ofBijective (assign cov) (bijective cov)

theorem exists_minimal (cov : A ⊔ C = ⊤) :
    ∃ S : Observer μ fit, minimalFor (binaryMenu A C) S :=
  ⟨_, (assign cov ⟨⊥, Set.mem_Iic.mpr bot_le⟩).property⟩

theorem unique_minimal_iff (cov : A ⊔ C = ⊤) :
    (∃! S : Observer μ fit, minimalFor (binaryMenu A C) S) ↔
      A ⊓ C ≤ (I).box A ⊔ (I).box C := by
  rw [← free_eq_bot_iff]
  let e := minima cov
  constructor
  · rintro ⟨S, _, only⟩
    have eq : e ⟨_, Set.mem_Iic.mpr le_rfl⟩ = e ⟨⊥, Set.mem_Iic.mpr bot_le⟩ :=
      Subtype.ext ((only _ (e _).property).trans (only _ (e _).property).symm)
    exact congrArg Subtype.val (e.injective eq)
  intro z
  refine ⟨_, (e ⟨⊥, Set.mem_Iic.mpr bot_le⟩).property, fun T t => ?_⟩
  have eq : e.symm ⟨T, t⟩ = ⟨⊥, Set.mem_Iic.mpr bot_le⟩ :=
    Subtype.ext (bot_unique ((e.symm ⟨T, t⟩).property.trans z.le))
  exact congrArg Subtype.val ((e.apply_symm_apply ⟨T, t⟩).symm.trans (congrArg e eq))

theorem required_trace (cov : A ⊔ C = ⊤) :
    required A C ∈ traces J (either A C) ↔
      ∃ Y, required A C = J Y ⊓ A := by
  constructor
  · intro h
    obtain ⟨Y, eq⟩ := h A (.inl le_rfl)
    exact ⟨Y, by rwa [inf_eq_left.mpr (required_le cov)] at eq⟩
  rintro ⟨Y, e⟩ F (a | c)
  · exact ⟨Y, by rw [e, inf_assoc, inf_eq_right.mpr a]⟩
  obtain ⟨Z, z⟩ := old_report A
  have d := (comp C).symm.disjoint.mono_right c
  exact ⟨Z, by rw [required, inf_sup_right, disjoint_iff.mp d, sup_bot_eq, z]⟩

/-- The two forced reports in the unique-minimal case.
Both must be relatively old-open on their own validity events. -/
theorem least_iff (cov : A ⊔ C = ⊤) :
    (∃ S, IsLeast {S | Refinement μ fit S ∧ Binary S A C} S) ↔
      A ⊓ C ≤ (I).box A ⊔ (I).box C ∧
      (∃ Y, required A C = J Y ⊓ A) ∧ (∃ Z, required C A = J Z ⊓ C) := by
  have sym := (sup_comm _ _).trans cov
  have swap : either C A = either A C := by ext; exact or_comm
  rw [← required_trace cov, ← required_trace sym, swap]
  constructor
  · intro least
    have no := binary_least_overlap cov least
    have zero := (free_eq_bot_iff A C).mpr no
    obtain ⟨S, l⟩ := least
    obtain ⟨e, s, _⟩ := (least_trace_iff fit (either_lower A C)).mp l
    let T : Observer μ fit := ⟨_, s⟩
    have m : minimalFor (binaryMenu A C) T :=
      ⟨l.1.2, fun {W} w _ => l.2 ⟨W.property, w⟩⟩
    obtain ⟨U, V, p, t⟩ := minimal_binary_iff.mp m
    change S = _ at t
    have u := p.decompose
    have v := p.swap.decompose
    rw [zero, inf_bot_eq, sup_bot_eq] at u
    rw [free_symm C, zero, inf_bot_eq, sup_bot_eq] at v
    rw [u, v, ← e, t]
    exact ⟨no, p.first, p.second⟩
  rintro ⟨no, a, c⟩
  have full := (free_comp A C).sup_eq_top
  rw [(free_eq_bot_iff A C).mpr no, sup_bot_eq] at full
  have p : Allocation A C (required A C) (required C A) :=
    ⟨full, required_le cov, required_le sym, le_sup_left, le_sup_left, required_overlap cov⟩
  have ok : Binary (traces J (either A C)) A C := by
    obtain ⟨W, eq, good⟩ := either_solves full a c
    exact ⟨W, eq, fun i => ⟨(good i).1,
      (good i).2.imp (·.trans p.left) (·.trans p.right)⟩⟩
  exact ⟨_, (least_trace_iff fit (either_lower A C)).mpr
    ⟨rfl, finite_descent fit (either_finite _ _) (either_lower _ _) ok, ok⟩⟩


end Allocation

end
end LocaleLean.Integration.EventTask
