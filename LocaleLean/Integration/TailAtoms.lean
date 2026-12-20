/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SigmaFiniteZeros
import LocaleLean.Integration.LowerRays
import LocaleLean.Integration.PointNeighborhoods

/-! # A chain of tails and its region lattice

Each nonempty observable is a tail of the natural numbers. Its σ-points
include a limit point witnessing nonemptiness. The ordinary points are
complemented atoms. They cover the top, but their join acquires the limit.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice
namespace TailOpens
noncomputable section
open SigmaSublocale (kernel openSub closedSub)

abbrev Opens := LowerSet ℕᵒᵈ
abbrev Region := SigmaSublocale Opens

def tail (n : ℕ) : Opens := LowerSet.Iic (OrderDual.toDual n)

theorem tail_le {n : ℕ} {a : Opens} : tail n ≤ a ↔ OrderDual.toDual n ∈ a :=
  LowerSet.Iic_le

theorem basis : SigmaFrame.HasCountableBasis Opens :=
  ⟨tail,fun _ _ h i m => tail_le.mp (h (OrderDual.ofDual i) (tail_le.mpr m))⟩

def evalAt (n : ℕ) : Point Opens where
  toFun a := OrderDual.toDual n ∈ a
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_σSup' f := by
    change (OrderDual.toDual n ∈ ((⨆ i, f i) : Opens)) = _
    apply propext
    rw [Point.σSup_prop_iff]
    exact SetLike.mem_coe.symm.trans (by rw [LowerSet.coe_iSup]; exact Set.mem_iUnion)

def limit : Point Opens := SigmaSublocale.cutPoint le_total ⊥ (fun e =>
  (show OrderDual.toDual 0 ∈ (⊥ : Opens) by rw [e]; trivial : False))

theorem limit_iff (a : Opens) : limit a ↔ a ≠ ⊥ :=
  not_congr (le_bot_iff)

def dot (i : ℕ) : Region := kernel (evalAt i)
def star : Region := kernel limit

theorem dot_atom (i : ℕ) : IsAtom (dot i) := (evalAt i).kernel_atom
theorem star_atom : IsAtom star := limit.kernel_atom

theorem tail_hit (i n : ℕ) : dot i ≤ openSub (tail n) ↔ n ≤ i :=
  (evalAt i).kernel_le_open_iff _

theorem star_tail (n : ℕ) : star ≤ openSub (tail n) := by
  apply (limit.kernel_le_open_iff _).mpr
  exact fun h => ((evalAt n).monotone h (show n ≤ n from le_rfl) : False)

theorem dot_le_dot {i j : ℕ} : dot i ≤ dot j ↔ i = j := by
  refine ⟨fun l => ?_,fun e => (congrArg dot e).le⟩
  have e := ((dot_atom j).le_iff.mp l).resolve_left (dot_atom i).ne_bot
  exact le_antisymm ((tail_hit j i).mp (e.ge.trans ((tail_hit i i).mpr le_rfl)))
    ((tail_hit i j).mp (l.trans ((tail_hit j j).mpr le_rfl)))

theorem star_miss (i : ℕ) : ¬ star ≤ dot i := by
  intro l
  have e := ((dot_atom i).le_iff.mp l).resolve_left star_atom.ne_bot
  exact Nat.not_succ_le_self i ((tail_hit i (i+1)).mp (e.ge.trans (star_tail _)))

theorem dot_miss (i : ℕ) : ¬ dot i ≤ star := fun l =>
  star_miss i (((star_atom.le_iff.mp l).resolve_left (dot_atom i).ne_bot).ge)

theorem covers {A : Region} (h : ∀ i, dot i ≤ A) : A = ⊤ := by
  apply top_unique
  intro a b e
  exact SetLike.ext fun i => (show (i ∈ a) = (i ∈ b) from h (OrderDual.ofDual i) a b e).to_iff

theorem cover : σSup dot = ⊤ := covers (le_σSup dot)

theorem complemented (n : ℕ) : IsComplemented (dot n) := by
  let W := SigmaSublocale.principalCongr (tail n) (tail (n+1))
  have top : dot n ⊔ W = ⊤ := by
    apply covers
    intro i
    by_cases e : i = n
    · rw [e]; exact le_sup_left
    refine le_sup_of_le_right (SigmaSublocale.le_principalCongr_iff.mpr ?_)
    exact propext (show n ≤ i ↔ n+1 ≤ i by omega)
  have miss : ¬ dot n ≤ W := by
    intro l
    have e : (n ≤ n) = (n+1 ≤ n) := SigmaSublocale.le_principalCongr_iff.mp l
    exact Nat.not_succ_le_self n (e.mp le_rfl)
  exact ⟨W,IsCompl.of_eq (((dot_atom n).le_iff.mp inf_le_left).resolve_right
    fun e => miss (e.ge.trans inf_le_right)) top⟩

abbrev initial (n : ℕ) := partialSup dot n

theorem split_at (n : ℕ) : initial n ⊔ openSub (tail n) = ⊤ := by
  apply covers
  intro i
  rcases lt_or_ge i n with l|l
  · exact le_sup_of_le_left (le_partialSup dot l)
  exact le_sup_of_le_right ((tail_hit i n).mpr l)

theorem dot_initial (i n : ℕ) : dot i ≤ initial n ↔ i < n := by
  induction n with
  | zero => simp [initial,partialSup,(dot_atom i).ne_bot]
  | succ n ih =>
    rw [initial,partialSup_succ,atom_or (dot_atom i),dot_le_dot,← initial,ih]
    omega

theorem star_initial (n : ℕ) : ¬ star ≤ initial n := by
  induction n with
  | zero => exact fun h => star_atom.ne_bot (bot_unique h)
  | succ n ih =>
    rw [initial,partialSup_succ,atom_or star_atom]
    exact not_or.mpr ⟨star_miss _,ih⟩

theorem contains_tail {a : Opens} (h : a ≠ ⊥) : ∃ n, tail n ≤ a := by
  by_contra! k
  apply h
  exact bot_unique fun i m => ((k (OrderDual.ofDual i)).not_ge (tail_le.mpr m)).elim

variable {A B : Region}

theorem missing_iff : ¬ star ≤ A ↔ ∃ n, A ≤ initial n := by
  refine ⟨fun h => ?_,fun ⟨n,l⟩ e => star_initial n (e.trans l)⟩
  obtain ⟨a,b,t,f,r⟩ := limit.misses h
  obtain ⟨n,l⟩ := contains_tail ((limit_iff a).mp t)
  have e : A ⊓ openSub a = ⊥ := by
    rw [(SigmaSublocale.rel_iff_restrictions A a b).mp r,
      not_not.mp (mt (limit_iff b).mpr f),SigmaSublocale.openSub_bot,inf_bot_eq]
  have z : A ⊓ openSub (tail n) = ⊥ :=
    bot_unique ((inf_le_inf_left A (SigmaSublocale.openSub_mono l)).trans e.le)
  refine ⟨n,?_⟩
  calc
    A = A ⊓ (initial n ⊔ openSub (tail n)) := by rw [split_at,inf_top_eq]
    _ ≤ initial n := by rw [inf_sup_left,z,sup_bot_eq]; exact inf_le_right

theorem local_le (n : ℕ) (h : ∀ i < n, dot i ≤ A → dot i ≤ B) :
    A ⊓ initial n ≤ B := by
  induction n with
  | zero => simp [initial,partialSup]
  | succ n ih =>
    rw [initial,partialSup_succ,inf_sup_left]
    refine sup_le ?_ (ih fun i l => h i (Nat.lt_succ_of_lt l))
    rcases (dot_atom n).le_iff.mp (show A ⊓ dot n ≤ dot n from inf_le_right) with z|e
    · rw [z]; exact bot_le
    exact inf_le_right.trans (h n (Nat.lt_succ_self _) (e.ge.trans inf_le_left))

/-- Both kinds of points are needed to distinguish all regions. -/
theorem le_iff : A ≤ B ↔ (∀ i, dot i ≤ A → dot i ≤ B) ∧ (star ≤ A → star ≤ B) := by
  refine ⟨fun l => ⟨fun _ e => e.trans l,fun e => e.trans l⟩,?_⟩
  rintro ⟨d,s⟩
  have k (n) : A ⊓ initial n ≤ B := local_le n fun i _ => d i
  by_cases l : star ≤ A
  swap
  · obtain ⟨n,e⟩ := missing_iff.mp l
    exact (inf_eq_left.mpr e).ge.trans (k n)
  intro a b r
  have e : limit a = limit b := s l _ _ r
  by_cases t : limit a
  swap
  · have a0 := not_not.mp (mt (limit_iff a).mpr t)
    have b0 := not_not.mp (mt (limit_iff b).mpr (mt e.mpr t))
    rw [a0,b0]; exact A.refl _
  obtain ⟨n,lo⟩ := contains_tail ((limit_iff _).mp ((limit.map_inf a b).mpr ⟨t,e.mp t⟩))
  have u : (openSub (tail n)).rel a b :=
    (inf_eq_right.mpr (lo.trans inf_le_left)).trans (inf_eq_right.mpr (lo.trans inf_le_right)).symm
  have h := (SigmaSublocale.sup_rel (A ⊓ initial n) (A ⊓ openSub (tail n)) a b).mpr
    ⟨k n _ _ r,(show A ⊓ openSub (tail n) ≤ openSub (tail n) from inf_le_right) _ _ u⟩
  rwa [← inf_sup_left,split_at,inf_top_eq] at h

end
end TailOpens
