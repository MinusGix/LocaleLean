/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DiagramUnion
import LocaleLean.Integration.RefinementCollapse
import LocaleLean.Integration.CoinDiagram
import LocaleLean.Integration.SurvivalCriterion

/-! # All countably directed diagrams of measured coin embeddings occur

Gluing at the level of opens yields a faithfully measured regular
pointless logic. The original nodes are cofinal among its measured
coin copies. On the specified index preorder the given transitions
are recovered exactly.
-/

open Order SigmaSublocale SigmaValuation SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace
open NullPieces NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
universe u
variable {ι : Type u} [Preorder ι] {Y : Type u} [SigmaFrame Y] {ν : SigmaValuation Y}

abbrev CoinSystem (ι : Type*) [Preorder ι] :=
  SigmaFrame.DirectedDiagram (fun _ : ι => X)

namespace CoinSystem
variable {D : CoinSystem ι} {i j k : ι}

def Priced (D : CoinSystem ι) :=
  ∀ {i j} (l : i ≤ j) (x : X), (μ) (D.step l x) = (μ) x

variable (r : Priced D)

def Priced.law (r : Priced D) : SigmaValuation D.Limit :=
  D.law (fun _ => μ) r

def Priced.node (r : Priced D) (i : ι) : CoinCopy r.law :=
  ⟨D.hom i,D.law_apply (fun _ => μ) r i⟩

theorem Priced.covers : CoinCopy.Covers r.law := by
  intro s
  obtain ⟨i,t,e⟩ := D.sequence s
  exact ⟨r.node i,fun n => ⟨t n,e n⟩⟩

theorem Priced.cofinal (c : CoinCopy r.law) : ∃ j, c ≤ r.node j := by
  obtain ⟨b,k⟩ := random_basis
  obtain ⟨i,t,e⟩ := D.sequence (fun n => c.j (b n))
  exact ⟨i,CoinCopy.le_of_basis k (fun n => ⟨t n,e n⟩)⟩

theorem Priced.refines (l : i ≤ j) : r.node i ≤ r.node j :=
  CoinCopy.le_iff.mpr fun u => ⟨D.step l u,D.comm l u⟩

theorem Priced.transition (l : i ≤ j) :
    CoinCopy.transition (r.refines l) = D.step l := by
  apply SigmaFrameHom.ext
  intro u
  exact (r.node j).injective
    ((CoinCopy.transition_apply _ _).trans (D.comm l u).symm)

def ofCovers (h : CoinCopy.Covers ν) : CoinSystem (CoinCopy ν) where
  step := fun {_ _} l => CoinCopy.transition l
  inj := fun {_ _} l => CoinCopy.transition_injective l
  refl := CoinCopy.transition_refl
  comp := fun {_ _ _} i j => CoinCopy.transition_comp i j
  start := (h.one ⊥).nonempty
  upper := h.upper

theorem priced_ofCovers (h : CoinCopy.Covers ν) : Priced (ofCovers h) :=
  fun {_ _} l => CoinCopy.transition_price l

def persistent (D : CoinSystem ι) (i : ι) : Set Exact :=
  {p | ∀ j, ∀ h : i ≤ j, pullback (D.step h) p.val.val ≠ ⊥}

open SigmaValuation.ExactChange

theorem Priced.survival (i : ι) :
    survivors μ (pullback (r.node i).j) = persistent D i := by
  ext p
  change pullback (D.system.inc i) p.val.val ≠ ⊥ ↔ _
  rw [ne_eq,D.system.eventually_bot]
  exact not_exists.trans (forall_congr' fun _ => not_exists)

theorem persistent_ofCovers (h : CoinCopy.Covers ν) (c : CoinCopy ν) :
    persistent (ofCovers h) c = survivors μ (pullback c.j) := by
  ext p
  change _ ↔ pullback (h.system.inc c) p.val.val ≠ ⊥
  rw [ne_eq,h.system.eventually_bot]
  exact (not_exists.trans (forall_congr' fun _ => not_exists)).symm

end CoinSystem
end CantorSpace
end
