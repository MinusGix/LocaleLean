/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StreamFaithful
import LocaleLean.Integration.FrequencyLaw
import LocaleLean.Integration.Adherence

/-! # Ordinary closed supports of regions

Each region, including a nonempty null region, has a closed support
in the ordinary stream space. A pair of complementary regions comes
from an ordinary clopen partition exactly when the supports are disjoint.
-/

namespace CantorSpace.ClosedNull
open TopologicalSpace MeasureTheory Filter NoAlarm NullPieces SigmaSublocale
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "m" => cantorMeasure
local notation "μ" => randomValuation


/-- The support consists of the streams whose every ordinary open
neighborhood meets the region in the random locale. -/
def support (A : L) : Set Ω :=
  {x | ∀ u : V, x ∈ u → A ⊓ openSub (randomMap u) ≠ ⊥}

theorem closed_support (A : L) : IsClosed (support A) := by
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro x hx
  change ¬ ∀ u : V, x ∈ u → A ⊓ openSub (randomMap u) ≠ ⊥ at hx
  push Not at hx
  obtain ⟨u,mem,z⟩ := hx
  exact ⟨u,fun _ hy h => h u hy z,u.isOpen,mem⟩

theorem support_mono : Monotone support :=
  fun _ _ le _ hx u mem z => hx u mem (bot_unique ((inf_le_inf_right _ le).trans z.le))

def outside (A : L) : V := ⟨(support A)ᶜ,(closed_support A).isOpen_compl⟩

/-- A simultaneous disjointness statement. The join of disjoint open
neighborhoods still misses the region, by countable generation. -/
theorem outside_disjoint (A : L) : Disjoint A (openSub (randomMap (outside A))) := by
  obtain ⟨a,zero,greatest⟩ := exists_greatest_rep random_basis A ⊥
  have dis : Disjoint A (openSub a) :=
    (openSub_isCompl_closedSub a).le_right_iff.mp
      ((le_closedSub_iff_rel_bot A a).mpr (A.symm zero))
  obtain ⟨U,_,maximal⟩ := largest_open a
  apply dis.mono_right
  apply openSub_mono
  apply (maximal _).mpr
  intro x hx
  by_contra out
  apply hx
  intro u mem z
  have h := (openSub_isCompl_closedSub _).le_right_iff.mpr (disjoint_iff.mpr z)
  have sub : randomMap u ≤ a := greatest _ (by
    rw [bot_sup_eq]
    exact A.symm ((le_closedSub_iff_rel_bot A _).mp h))
  exact out (((maximal u).mp sub) mem)

theorem support_nonempty {A : L} (nz : A ≠ ⊥) : (support A).Nonempty := by
  by_contra h
  have e : outside A = ⊤ := by
    ext x
    exact iff_of_true (fun hx => h ⟨x,hx⟩) trivial
  have z := (outside_disjoint A).eq_bot
  rw [e,randomMap.map_top,openSub_top,inf_top_eq] at z
  exact nz z

theorem full_support {u : V} (h : openSub (randomMap u) = ⊥) : u = ⊥ := by
  apply Frequency.full_support fairCoin (fun b => by rw [fairCoin_singleton]; simp)
  change randomValuation (randomMap u) = 0
  rw [← randomValuation.outerSub_openSub,h,randomValuation.outerSub_bot]

theorem support_union {A B : L} (c : IsCompl A B) :
    support A ∪ support B = Set.univ := by
  have le : openSub (randomMap (outside A ⊓ outside B)) ≤ A ⊓ B := by
    rw [randomMap.map_inf,openSub_inf,inf_comm]
    exact inf_le_inf (c.le_left_iff.mpr (outside_disjoint B).symm)
      (c.le_right_iff.mpr (outside_disjoint A).symm)
  have zero := full_support (bot_unique (le.trans c.inf_eq_bot.le))
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  have mem : x ∈ outside A ⊓ outside B :=
    ⟨fun h => hx (Or.inl h),fun h => hx (Or.inr h)⟩
  rw [zero] at mem
  exact mem

/-- These are clopens lifted from ordinary streams. The random quotient
has additional clopens with overlapping ordinary supports. -/
def OrdinaryClopen (A : L) : Prop :=
  ∃ u : V, IsClosed (u : Set Ω) ∧ A = openSub (randomMap u)

theorem ordinary_clopen_iff {A B : L} (c : IsCompl A B) :
    OrdinaryClopen A ↔ Disjoint (support A) (support B) := by
  constructor
  · rintro ⟨u,cl,rfl⟩
    let v : V := ⟨(u : Set Ω)ᶜ,cl.isOpen_compl⟩
    apply Set.disjoint_left.mpr
    intro x ha hb
    by_cases mem : x ∈ u
    · exact hb u mem c.symm.inf_eq_bot
    apply ha v mem
    rw [← openSub_inf,← randomMap.map_inf,show u ⊓ v = ⊥ by ext; simp [v],
      randomMap.map_bot,openSub_bot]
  intro d
  have eq : (outside B : Set Ω) = support A :=
    Set.ext fun x => ⟨fun hx => (show x ∈ support A ∪ support B by
      rw [support_union c]; trivial).resolve_right hx,
      fun hx hy => Set.disjoint_left.mp d hx hy⟩
  refine ⟨outside B,eq.symm ▸ closed_support A,le_antisymm ?_
    (c.le_left_iff.mpr (outside_disjoint B).symm)⟩
  have cover : outside B ⊔ outside A = ⊤ := by
    apply top_unique
    intro x _
    change x ∈ (outside B : Set Ω) ∨ x ∉ support A
    rw [eq]
    exact Classical.em _
  have top : openSub (randomMap (outside B)) ⊔ openSub (randomMap (outside A)) = ⊤ := by
    rw [← openSub_sup,← randomMap.map_sup,cover,randomMap.map_top,openSub_top]
  calc
    A = A ⊓ (openSub (randomMap (outside B)) ⊔ openSub (randomMap (outside A))) := by
      rw [top,inf_top_eq]
    _ ≤ _ := by rw [inf_sup_left,(outside_disjoint A).eq_bot,sup_bot_eq]; exact inf_le_right

end
end CantorSpace.ClosedNull
