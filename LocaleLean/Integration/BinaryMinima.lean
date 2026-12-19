/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.SplitBoundary

/-! # Minimal solutions of a binary menu

A minimal observer can keep a double certificate only where both
answers were already certifiable. When the overlap has no old
certificates, the minimal solutions are exactly the single decisions
that allocate its subevents to the two answers, without duplication.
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

variable {D F G E A C U V W : Hull μ fit} {S T : Observer μ fit}

def minimalFor (P : LowerSet H) (S : Observer μ fit) : Prop :=
  Minimal (fun T : Observer μ fit => Solves P T.val) S

/-- In a minimal solution, the restriction outside an open E is old
as soon as one good report covers that entire restriction. -/
theorem minimal_trace {P : LowerSet H} (m : minimalFor P S)
    (u : U ∈ S.val) (good : U ∈ P) (e : E ∈ S.val) (cov : U ⊔ E = ⊤)
    (w : W ∈ S.val) : ∃ Y, W ⊔ E = J Y ⊔ E := by
  let T : Observer μ fit := ⟨_, S.property.restrictTrace fit e⟩
  have sub : T ≤ S := fun _ h => h.1
  suffices ok : Solves P T.val from (show W ∈ RestrictTrace μ fit S.val E from
    (show S ≤ T from m.2 ok sub) w).2
  obtain ⟨B, full, ok⟩ := m.1
  let R : ℕ → H
    | 0 => U
    | i+1 => B i ⊓ E
  refine ⟨R, top_unique (cov.ge.trans (sup_le (le_σSup R 0) ?_)), ?_⟩
  · refine (top_inf_eq E).ge.trans ?_
    rw [← full, SigmaFrame.σSup_inf_eq]
    exact σSup_le _ _ fun i => le_σSup R (i+1)
  rintro (_ | i)
  · exact ⟨⟨u, ⊤, by rw [(J).map_top, top_sup_eq]; exact cov⟩, good⟩
  refine ⟨⟨(S.property.family fit).inf (ok i).1 e, ⊥, ?_⟩, P.lower inf_le_left (ok i).2⟩
  change B i ⊓ E ⊔ E = _
  rw [sup_eq_right.mpr inf_le_right, (J).map_bot, bot_sup_eq]

theorem minimal_overlap_one {P : LowerSet H} (m : minimalFor P S)
    (u : U ∈ S.val) (good : U ∈ P) (v : V ∈ S.val) (cov : U ⊔ V = ⊤) :
    U ⊓ V ≤ (I).box V := by
  obtain ⟨Y, K, c, eq⟩ := (hull_covers fit).normal_form
    (faithful μ fit) (complemented μ fit) (U ⊓ V)
  rw [← eq]
  apply σSup_le
  intro i
  have le := (le_σSup K i).trans eq.le
  have pair : U ⊔ (V ⊓ J (Y i)) = ⊤ := by
    rw [sup_inf_left, cov, top_inf_eq]
    exact top_unique ((c i).symm.sup_eq_top.ge.trans
      (sup_le_sup_right (le.trans inf_le_left) _))
  obtain ⟨R, r⟩ := minimal_trace m u good
    ((S.property.family fit).inf v ((S.property.family fit).old (Y i))) pair v
  rw [sup_eq_left.mpr inf_le_left] at r
  have sub : J R ≤ V := le_sup_left.trans r.ge
  have inside : K i ≤ J R ⊔ J (Y i) :=
    (le.trans inf_le_right).trans (r.le.trans (sup_le_sup_left inf_le_right _))
  have pos := (c i).symm.inf_left_le_of_le_sup_right inside
  rw [inf_idem] at pos
  exact pos.trans (old_le (Set.mem_range_self _) sub)

/-- This applies to any hereditary task and any two good covering
reports, including menus with old certificates on the overlap. -/
theorem minimal_overlap {P : LowerSet H} (m : minimalFor P S)
    (u : U ∈ S.val) (a : U ∈ P) (v : V ∈ S.val) (b : V ∈ P) (cov : U ⊔ V = ⊤) :
    U ⊓ V = (I).box U ⊓ (I).box V :=
  le_antisymm (le_inf ((inf_comm U V).le.trans
    (minimal_overlap_one m v b u ((sup_comm _ _).trans cov)))
    (minimal_overlap_one m u a v cov)) (inf_le_inf ((I).le _) ((I).le _))

theorem binary_pair (s : Binary S.val A C) :
    ∃ U V, U ∈ S.val ∧ V ∈ S.val ∧ U ≤ A ∧ V ≤ C ∧ U ⊔ V = ⊤ := by
  obtain ⟨L, fix⟩ := family_interior fit (S.property.family fit)
  obtain ⟨W, full, ok⟩ := s
  refine ⟨_, _, (fix _).mp (L.idem A), (fix _).mp (L.idem C), L.le _, L.le _,
    top_unique (full.ge.trans (σSup_le _ _ fun i => ?_))⟩
  have h := (fix _).mpr (ok i).1
  exact (ok i).2.elim (fun le => (L.greatest h le).trans le_sup_left)
    (fun le => (L.greatest h le).trans le_sup_right)

/-- An assignment retains all old answers, covers, and has no
overlap beyond the old double certificates. -/
structure Allocation (A C U V : H) : Prop where
  cover : U ⊔ V = ⊤
  left : U ≤ A
  right : V ≤ C
  old_left : (oldInterior μ fit).box A ≤ U
  old_right : (oldInterior μ fit).box C ≤ V
  overlap : U ⊓ V ≤ (oldInterior μ fit).box A ⊓ (oldInterior μ fit).box C

namespace Allocation
variable (p : Allocation A C U V)

theorem swap (p : Allocation A C U V) : Allocation C A V U :=
  ⟨(sup_comm _ _).trans p.cover, p.right, p.left, p.old_right, p.old_left,
    by rw [inf_comm V, inf_comm ((I).box C)]; exact p.overlap⟩

include p

theorem old : U ⊓ V ∈ Set.range J := by
  rw [le_antisymm p.overlap (inf_le_inf p.old_left p.old_right)]
  exact ((original fit μ).family fit).inf (old_report _) (old_report _)

theorem first : U ∈ traces J (either U V) := by
  obtain ⟨Y, eq⟩ := p.old
  rintro D (l | r)
  · exact ⟨⊤, by rw [(J).map_top, top_inf_eq, inf_eq_right.mpr l]⟩
  exact ⟨Y, by rw [eq, inf_assoc, inf_eq_right.mpr r]⟩

theorem second : V ∈ traces J (either U V) := by
  rintro D (l | r)
  · exact p.swap.first D (.inr l)
  exact p.swap.first D (.inl r)

theorem fitted : Refinement μ fit (traces J (either U V)) :=
  finite_descent fit (either_finite _ _) (either_lower _ _)
    (either_solves p.cover p.first p.second)

theorem solves : Binary (traces J (either U V)) A C := by
  obtain ⟨W, cov, ok⟩ := either_solves p.cover p.first p.second
  exact ⟨W, cov, fun i => ⟨(ok i).1,
    (ok i).2.imp (·.trans p.left) (·.trans p.right)⟩⟩

/-- The two reports can be recovered as the maximal evidence
for the two answers in the observer they generate. -/
theorem greatest_left (w : W ∈ traces J (either U V)) (le : W ≤ A) : W ≤ U := by
  obtain ⟨Y, eq⟩ := w V (.inr le_rfl)
  have sub : J Y ≤ A := by
    refine (inf_top_eq (J Y)).ge.trans ?_
    rw [← p.cover, inf_sup_left, ← eq]
    exact sup_le (inf_le_right.trans p.left) (inf_le_left.trans le)
  refine (inf_top_eq W).ge.trans ?_
  rw [← p.cover, inf_sup_left, eq]
  exact sup_le inf_le_right (inf_le_left.trans ((old_le (Set.mem_range_self _) sub).trans
    p.old_left))

theorem greatest_right (w : W ∈ traces J (either U V)) (le : W ≤ C) : W ≤ V :=
  p.swap.greatest_left (fun D h => w D (Or.symm h)) le

theorem minimal (eq : S.val = traces J (either U V)) : minimalFor (binaryMenu A C) S := by
  refine ⟨by change Binary S.val A C; rw [eq]; exact p.solves, ?_⟩
  intro T sol sub
  have small : T.val ⊆ traces J (either U V) := Set.Subset.trans sub eq.le
  have cover : Binary T.val U V := by
    obtain ⟨W, cov, ok⟩ := sol
    refine ⟨W, cov, fun i => ⟨(ok i).1, ?_⟩⟩
    have w := small (ok i).1
    exact (ok i).2.imp (p.greatest_left w) (p.greatest_right w)
  exact Set.Subset.trans eq.le (forced (T.property.family fit) cover)

theorem unique {U' V' : H} (q : Allocation A C U' V')
    (eq : traces J (either U V) = traces J (either U' V')) : U = U' ∧ V = V' :=
  ⟨le_antisymm (q.greatest_left (eq ▸ p.first) p.left)
    (p.greatest_left (eq.symm ▸ q.first) q.left),
   le_antisymm (q.greatest_right (eq ▸ p.second) p.right)
    (p.greatest_right (eq.symm ▸ q.second) q.right)⟩

end Allocation

theorem minimal_binary_iff : minimalFor (binaryMenu A C) S ↔
    ∃ U V, Allocation A C U V ∧ S.val = traces J (either U V) := by
  refine ⟨fun m => ?_, fun ⟨_, _, p, eq⟩ => p.minimal eq⟩
  obtain ⟨L, fix⟩ := family_interior fit (S.property.family fit)
  have mem (F) := (fix _).mp (L.idem F)
  have old (F) : (I).box F ≤ L.box F :=
    L.greatest ((fix _).mpr (old_mem (S.property.family fit) F)) ((I).le F)
  have cov : L.box A ⊔ L.box C = ⊤ := by
    obtain ⟨U, V, u, v, a, c, e⟩ := binary_pair (S := S) (A := A) (C := C) m.1
    exact top_unique (e.ge.trans (sup_le_sup (L.greatest ((fix _).mpr u) a)
      (L.greatest ((fix _).mpr v) c)))
  have p : Allocation A C (L.box A) (L.box C) := by
    refine ⟨cov, L.le A, L.le C, old A, old C, ?_⟩
    rw [minimal_overlap m (mem A) (.inl (L.le _)) (mem C) (.inr (L.le _)) cov]
    exact inf_le_inf ((I).mono (L.le _)) ((I).mono (L.le _))
  let T : Observer μ fit := ⟨_, p.fitted⟩
  have sub : T ≤ S := forced (S.property.family fit) (either_solves cov (mem A) (mem C))
  exact ⟨_, _, p, Set.Subset.antisymm (show S ≤ T from m.2 p.solves sub) sub⟩


end
end LocaleLean.Integration.EventTask
