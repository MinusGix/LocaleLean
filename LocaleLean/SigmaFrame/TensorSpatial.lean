/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.JointComparison
import LocaleLean.SigmaSublocale.OfSet

/-! # The product of a locally compact space is spatial

If `Y` is locally compact, the pointless product of the opens of `X` and `Y` is the σ-frame of
opens of the ordinary product (`spatial_bijective`). Both spaces are second countable.
-/

open SigmaCompleteLattice SigmaFrame SigmaFrame.Tensor TopologicalSpace Set
universe u

namespace SigmaFrame.Tensor

theorem tmul_mono {X Y : Type u} [SigmaFrame X] [SigmaFrame Y] [DecidableEq X] [DecidableEq Y]
    {a c : X} {b d : Y} (h : a ≤ c) (k : b ≤ d) : tmul a b ≤ tmul c d :=
  inf_le_inf (inl.monotone h) (inr.monotone k)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [DecidableEq (Opens X)] [DecidableEq (Opens Y)] [SecondCountableTopology X]
  [SecondCountableTopology Y] [LocallyCompactSpace Y]

omit [SecondCountableTopology X] [SecondCountableTopology Y] [LocallyCompactSpace Y] in
/-- A rectangle with a relatively compact side that is covered by rectangles as a set is
covered by them in the tensor product. -/
theorem compact_rect_le {a : Opens X} {V : Opens Y} {K : Set Y} (cK : IsCompact K)
    (VK : (V : Set Y) ⊆ K) (c : ℕ → Opens X) (d : ℕ → Opens Y)
    (cov : (a : Set X) ×ˢ K ⊆ ⋃ n, (c n : Set X) ×ˢ (d n : Set Y)) :
    tmul a V ≤ σSup fun n => tmul (c n) (d n) := by
  classical
  -- finitely many indices suffice on each vertical fibre
  let A (F : Finset ℕ) : Opens X := F.inf c
  have each (x : a) : ∃ F : Finset ℕ, (x : X) ∈ A F ∧ K ⊆ ⋃ n ∈ F, (d n : Set Y) := by
    let D (n : ℕ) : Set Y := {y | y ∈ d n ∧ (x : X) ∈ c n}
    have oD (n) : IsOpen (D n) := by
      by_cases h : (x : X) ∈ c n
      · have : D n = d n := by ext y; exact and_iff_left h
        rw [this]; exact (d n).isOpen
      · have : D n = ∅ := by ext y; exact ⟨fun hy => (h hy.2).elim, fun hy => hy.elim⟩
        rw [this]; exact isOpen_empty
    obtain ⟨F, hF⟩ := cK.elim_finite_subcover D oD fun y hy => by
      obtain ⟨n, hn⟩ := mem_iUnion.mp (cov (show (x.val, y) ∈ _ from ⟨x.2, hy⟩))
      exact mem_iUnion.mpr ⟨n, hn.2, hn.1⟩
    refine ⟨F.filter fun n => (x : X) ∈ c n, ?_, fun y hy => ?_⟩
    · change x.val ∈ (Finset.inf _ c : Opens X)
      rw [← SetLike.mem_coe, Opens.coe_finset_inf]
      simp only [Finset.inf_eq_iInf, mem_iInter, Finset.mem_filter, iInf_eq_iInter]
      exact fun n hn => hn.2
    · obtain ⟨n, hn, h⟩ := mem_iUnion₂.mp (hF hy)
      exact mem_iUnion₂.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, h.2⟩, h.1⟩
  let G : Set (Finset ℕ) := {F | K ⊆ ⋃ n ∈ F, (d n : Set Y)}
  have ha : a ≤ σiSup fun F : G => A F := by
    intro x hx
    obtain ⟨F, h1, h2⟩ := each ⟨x, hx⟩
    exact le_σiSup (fun F : G => A F) ⟨F, h2⟩ h1
  refine (tmul_mono ha le_rfl).trans ?_
  rw [tmul_def, SigmaFrameHom.map_σiSup, σiSup_inf_eq]
  refine σiSup_le _ _ fun ⟨F, hF⟩ => ?_
  have hV : V ≤ F.sup d := fun y hy => by
    obtain ⟨n, hn, h⟩ := mem_iUnion₂.mp (hF (VK hy))
    exact Finset.le_sup (f := d) hn h
  have key : ∀ F' : Finset ℕ, F' ⊆ F → tmul (A F) (F'.sup d) ≤ σSup fun n => tmul (c n) (d n) := by
    intro F'
    induction F' using Finset.induction_on with
    | empty => intro _; rw [Finset.sup_empty, tmul_bot_right]; exact bot_le
    | insert n s _ ih =>
      intro h
      rw [Finset.sup_insert, tmul_sup_right]
      refine sup_le ?_ (ih ((Finset.subset_insert _ _).trans h))
      exact (tmul_mono (Finset.inf_le (h (Finset.mem_insert_self _ _))) le_rfl).trans
        (le_σSup (fun n => tmul (c n) (d n)) n)
  exact (tmul_mono le_rfl hV).trans (key F subset_rfl)

omit [SecondCountableTopology X] in
/-- Inclusion of open sets of the product can be read in the tensor product. -/
theorem le_of_spatial_le {W W' : Opens X ⊗σ Opens Y} (h : spatial W ≤ spatial W') : W ≤ W' := by
  obtain ⟨a, b, rfl⟩ := exists_rectangles W
  obtain ⟨c, d, rfl⟩ := exists_rectangles W'
  refine σSup_le _ _ fun i => ?_
  have cov : (a i : Set X) ×ˢ (b i : Set Y) ⊆ ⋃ n, (c n : Set X) ×ˢ (d n : Set Y) := by
    intro p hp
    have m : p ∈ spatial (σSup fun i => tmul (a i) (b i)) :=
      spatial.monotone (le_σSup (fun i => tmul (a i) (b i)) i) (by
        rw [← SetLike.mem_coe, spatial_rect]; exact hp)
    have k := h m
    rw [SigmaFrameHom.map_σSup, SigmaSublocale.mem_σSup] at k
    obtain ⟨n, hn⟩ := k
    rw [← SetLike.mem_coe, spatial_rect] at hn
    exact mem_iUnion.mpr ⟨n, hn⟩
  -- exhaust `b i` by opens inside compact subsets
  have loc (y : b i) : ∃ V : Opens Y, (y : Y) ∈ V ∧ ∃ K, IsCompact K ∧ (V : Set Y) ⊆ K ∧
      K ⊆ b i := by
    obtain ⟨K, hK, sub, cK⟩ := local_compact_nhds ((b i).isOpen.mem_nhds y.2)
    exact ⟨⟨interior K, isOpen_interior⟩, mem_interior_iff_mem_nhds.mpr hK, K, cK,
      interior_subset, sub⟩
  choose V hV K cK VK Kb using loc
  obtain ⟨T, count, e⟩ := isOpen_iUnion_countable (fun y => (V y : Set Y)) fun y => (V y).isOpen
  let _ := count.toEncodable
  have hb : b i ≤ σiSup fun y : T => V y := by
    intro y hy
    have : y ∈ ⋃ y ∈ T, (V y : Set Y) := by
      rw [e]; exact mem_iUnion.mpr ⟨⟨y, hy⟩, hV ⟨y, hy⟩⟩
    obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp this
    exact le_σiSup (fun y : T => V y) ⟨z, hz⟩ h
  refine (tmul_mono le_rfl hb).trans ?_
  rw [tmul_def, SigmaFrameHom.map_σiSup, inf_σiSup_eq]
  exact σiSup_le _ _ fun y => compact_rect_le (cK y) (VK y) c d
    ((prod_mono subset_rfl (Kb y)).trans cov)

/-- **The two products agree** when one factor is locally compact. -/
theorem spatial_bijective : Function.Bijective (spatial (X := X) (Y := Y)) :=
  ⟨fun _ _ h => le_antisymm (le_of_spatial_le h.le) (le_of_spatial_le h.ge), spatial_surjective⟩

end SigmaFrame.Tensor
