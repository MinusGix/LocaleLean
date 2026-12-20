/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullCardinals

/-! # Cofinal exact marks can leave all the ambiguity

An involution of the lattice fixes a cofinal family of dense exact
null regions. For the involution flipping just bit zero, independently
switching on invariant closed restrictions produces continuum many
different observable families while fixing every such mark.
-/

namespace CantorSpace.NullPieces
open SigmaSublocale NoAlarm Toggle SigmaCompleteLattice
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation

theorem exact_map (f : L ≃o L) {p : Piece} (g : IsGDelta p.val) :
    IsGDelta (f p.val) :=
  (null_gdelta_iff random_fitted (restrict f p)).mpr
    (((null_gdelta_iff random_fitted p).mp g).map (restrict f))

/-- Every involution fixes dense exact pieces cofinally. -/
theorem fixed_cofinal (f : L ≃o L) (inv : Function.Involutive f) :
    IsCofinal {p : Piece | p.val.IsGDelta ∧ IsDense p.val ∧ f p.val = p.val} := by
  classical
  intro p
  let d : Piece := ⟨BlockCodes.universal, BlockCodes.universal_null⟩
  let S : Set Piece := {p,d,restrict f p,restrict f d}
  have ct : S.Countable := by unfold S; exact Set.toFinite _ |>.countable
  let q : Piece := ⟨SupSet.sSup (Subtype.val '' S), (μ).nullPieces_closed _
    (by rintro _ ⟨a,_,rfl⟩; exact a.property) (ct.image _)⟩
  let g := exactEnvelope q
  have inside (a : Piece) (h : a ∈ S) : a.val ≤ g.val.val :=
    (_root_.le_sSup (Set.mem_image_of_mem _ h)).trans (le_exactEnvelope q)
  let w : Piece := ⟨g.val.val ⊓ f g.val.val, (μ).nullPieces_lower inf_le_left g.val.property⟩
  have sub (a : Piece) (ha : a ∈ S) (hf : restrict f a ∈ S) : a.val ≤ w.val :=
    le_inf (inside a ha) ((inv a.val).ge.trans (f.monotone (inside _ hf)))
  have gd : IsGDelta g.val.val := g.property
  refine ⟨w, ⟨(gdelta_iff_dual_lindelof random_fitted _).mpr
    (gd.dual_lindelof.sup (exact_map f gd).dual_lindelof),
    IsDense.mono (sub d (by simp [S]) (by simp [S])) BlockCodes.universal_dense, ?_⟩,
      sub p (by simp [S]) (by simp [S])⟩
  change f (g.val.val ⊓ f g.val.val) = _
  rw [map_inf,inv,inf_comm]

namespace LocalSwitch

/-- Use the same flip in all experiments. -/
abbrev mask : Set ℕ := {0}
local notation "r" => flip mask
local notation "s" => action mask

def marks : Set Piece := {p | p.val.IsGDelta ∧ IsDense p.val ∧ s p.val = p.val}

theorem cofinal : IsCofinal marks :=
  fixed_cofinal _ (fun p => (action mask).symm_apply_apply p)

theorem fixes_all (u : X) (inv : r u = u) (Z : L) (fix : s Z = Z) :
    switchOn mask u inv Z = Z := by
  change (Z ⊓ openSub u) ⊔ (s Z ⊓ closedSub u) = Z
  rw [fix, ← inf_sup_left, openSub_sup_closedSub, inf_top_eq]

/-- An invariant restriction of the first bit is observable after
switching exactly when the restriction misses the switched region. -/
theorem read (u : X) (inv : r u = u) (dense : ∀ v, u ⊓ v = ⊥ → v = ⊥)
    (b : X) (fixed : r b = b) :
    openSub (b ⊓ bit 0) ∈ family (restrict (switchOn mask u inv)) ↔ b ≤ u := by
  let f := switchOn mask u inv
  have split := bit_split mask 0 (Set.mem_singleton _)
  unfold family
  rw [extend_restrict]
  constructor
  · rintro ⟨v,eq⟩
    have image : f (openSub (b ⊓ bit 0)) = openSub v :=
      (congrArg f eq.symm).trans (twice mask u inv _)
    have cut : openSub (v ⊓ r (bit 0)) =
        openSub (b ⊓ r (bit 0)) ⊓ closedSub u := by
      rw [openSub_inf, ← image]
      change ((openSub _ ⊓ openSub u) ⊔ (s (openSub _) ⊓ closedSub u)) ⊓ _ = _
      rw [action_open, (flip mask).map_inf, fixed, inf_sup_right, inf_right_comm,
        ← openSub_inf, inf_assoc, split.inf_eq_bot, inf_bot_eq, openSub_bot,
        bot_inf_eq, bot_sup_eq, inf_right_comm, ← openSub_inf, inf_assoc, inf_idem]
    have empty : v ⊓ r (bit 0) = ⊥ := by
      apply dense
      apply bot_unique
      apply openSub_le_openSub_iff.mp
      rw [openSub_inf, cut, openSub_bot]
      exact (inf_le_inf_left _ inf_le_right).trans (openSub_inf_closedSub_eq_bot _).le
    rw [empty, openSub_bot] at cut
    have le : b ⊓ r (bit 0) ≤ u := openSub_le_openSub_iff.mp
      ((openSub_isCompl_closedSub _).le_left_iff.mpr (disjoint_iff.mpr cut.symm))
    have other := (flip mask).monotone le
    rw [(flip mask).map_inf, fixed, flip_twice, inv] at other
    have h := sup_le other le
    rwa [← inf_sup_left, split.sup_eq_top, inf_top_eq] at h
  intro le
  exact ⟨_, Toggle.fixes mask u inv _ (.inr ((closedSub_isCompl_openSub u).disjoint.mono_right
    (openSub_mono (inf_le_left.trans le))))⟩

/-- The first head after coordinate zero falls at n+1. -/
private def cell (n : ℕ) : X :=
  randomMap (cylinder ((Finset.range (n+1)).image Nat.succ)
    (fun i => decide (i = n+1))).elt

private theorem cell_inv (n : ℕ) : r (cell n) = cell n := by
  let U := (cylinder ((Finset.range (n+1)).image Nat.succ) (fun i => decide (i = n+1))).elt
  change randomMap (TopologicalSpace.Opens.comap (bits mask) U) = randomMap U
  apply congrArg randomMap
  ext x
  change bits mask x ∈ U ↔ x ∈ U
  simp only [U,mem_cylinder,Finset.forall_mem_image]
  apply forall_congr'
  intro i
  simp [bits_apply,mask]

private theorem cell_ne (n : ℕ) : cell n ≠ ⊥ := by
  intro err
  have h := congrArg randomValuation err
  rw [cell,randomValuation_map,cylinder_probability,(μ).map_bot] at h
  exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)) h

private theorem cell_disj {n k : ℕ} (ne : n ≠ k) : cell n ⊓ cell k = ⊥ := by
  unfold cell
  rw [← randomMap.map_inf,← randomMap.map_bot]
  apply congrArg randomMap
  apply bot_unique
  intro x hx
  have hn := (mem_cylinder _ _ _).mp hx.1
  have hk := (mem_cylinder _ _ _).mp hx.2
  have e := (hn (min n k + 1) (Finset.mem_image.mpr
    ⟨min n k, Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)),rfl⟩)).symm.trans
      (hk (min n k + 1) (Finset.mem_image.mpr
        ⟨min n k, Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)),rfl⟩))
  rcases ne.lt_or_gt with lt | lt
  · simp [min_eq_left lt.le,ne] at e
  simp [min_eq_right lt.le,ne.symm] at e

/-- Dense opens can omit any one nonempty test. -/
private theorem omit_cell (i : ℕ) :
    ∃ v : X, (∀ a, v ⊓ a = ⊥ → a = ⊥) ∧ ¬ cell i ≤ v := by
  have miss : ¬ openSub (cell i) ≤ BlockCodes.universal := by
    intro le
    have z := (μ).outerSub_mono le
    rw [(μ).outerSub_openSub, BlockCodes.universal_null] at z
    exact cell_ne i (randomValuation_faithful _ _ bot_le
      ((μ).map_bot.trans (le_zero_iff.mp z).symm)).symm
  rw [isFitted_le_iff random_fitted] at miss
  push Not at miss
  obtain ⟨v,sub,h⟩ := miss
  refine ⟨v,fun a e => BlockCodes.universal_dense a (sub _ _ ?_),
    fun le => h (openSub_mono le)⟩
  change ⊥ ⊓ v = a ⊓ v
  rw [bot_inf_eq,inf_comm,e]

/-- A dense open can contain an arbitrarily prescribed set of cells.
The pseudocomplement fills any region outside the union of the cells. -/
private theorem prescribe (A : Set ℕ) :
    ∃ u : X, r u = u ∧ (∀ a, u ⊓ a = ⊥ → a = ⊥) ∧ ∀ i, cell i ≤ u ↔ i ∈ A := by
  classical
  choose t dense miss using omit_cell
  let b (i) := if i ∈ A then cell i else cell i ⊓ t i
  obtain ⟨w,pseudo⟩ := random_basis.principalIdeals.implication (σSup cell) ⊥
  let v := w ⊔ σSup b
  have dv (a : X) (e : v ⊓ a = ⊥) : a = ⊥ := by
    have sub : a ≤ w := by
      apply (pseudo _).mpr
      rw [SigmaFrame.inf_σSup_eq]
      apply σSup_le
      intro i
      have h : cell i ⊓ t i ≤ v := by
        apply le_trans _ ((le_σSup b i).trans le_sup_right)
        unfold b
        split
        · exact inf_le_left
        exact le_rfl
      apply le_of_eq
      apply dense i
      rw [← inf_assoc,inf_right_comm,inf_comm (t i)]
      exact bot_unique ((inf_le_inf_right _ h).trans e.le)
    apply bot_unique
    exact (le_inf (sub.trans le_sup_left) le_rfl).trans e.le
  have test (i : ℕ) : cell i ≤ v ↔ i ∈ A := by
    refine ⟨fun le => ?_,fun mem => le_trans ?_ ((le_σSup b i).trans le_sup_right)⟩
    · by_contra bad
      apply miss i
      have dis : w ⊓ cell i ≤ ⊥ :=
        (inf_le_inf_left _ (le_σSup cell i)).trans ((pseudo w).mp le_rfl)
      have bound : σSup b ⊓ cell i ≤ t i := by
        rw [SigmaFrame.σSup_inf_eq]
        apply σSup_le
        intro j
        by_cases eq : j = i
        · subst j
          exact inf_le_left.trans (by simp [b,bad])
        have inside : b j ≤ cell j := by unfold b; split <;> simp
        exact (inf_le_inf_right _ inside).trans ((cell_disj eq).le.trans bot_le)
      exact (le_inf le le_rfl).trans (show v ⊓ cell i ≤ t i by
        unfold v; rw [inf_sup_right]; exact sup_le (dis.trans bot_le) bound)
    simp [b,mem]
  refine ⟨v ⊓ r v, by rw [(flip mask).map_inf,flip_twice,inf_comm], ?_, ?_⟩
  · intro a e
    rw [inf_assoc] at e
    have k := congrArg (flip mask) (dv _ e)
    rw [(flip mask).map_inf,flip_twice,(flip mask).map_bot] at k
    exact (flip_twice mask a).symm.trans
      ((congrArg (flip mask) (dv _ k)).trans (flip mask).map_bot)
  intro i
  refine ⟨fun h => (test i).mp (h.trans inf_le_left),fun mem => ?_⟩
  have sub := (test i).mpr mem
  exact le_inf sub ((cell_inv i).ge.trans ((flip mask).monotone sub))

theorem many :
    ∃ e : Set ℕ → (Piece ≃o Piece), Function.Injective (family ∘ e) ∧
      ∀ A, (∀ Z, (μ).outerSub (extend (e A) Z) = (μ).outerSub Z) ∧
        (∀ Z, s Z = Z → extend (e A) Z = Z) := by
  choose u inv dense pick using prescribe
  let e (A) := restrict (switchOn mask (u A) (inv A))
  have test (A i) : openSub (cell i ⊓ bit 0) ∈ family (e A) ↔ i ∈ A :=
    (read (u A) _ (dense A) _ (cell_inv i)).trans (pick A i)
  refine ⟨e,fun A B eq => Set.ext fun i => ?_,fun A => ?_⟩
  · change family (e A) = family (e B) at eq
    rw [← test, ← test B, eq]
  unfold e
  rw [extend_restrict]
  exact ⟨mass _ _ _, fixes_all _ _⟩

theorem not_determining : ¬ Determines marks := by
  intro h
  obtain ⟨e,inj,he⟩ := many
  have same (A) : family (e A) = Set.range openSub :=
    h _ (he A).1 (fun p hp => Subtype.ext
      ((extend_piece _ _).symm.trans ((he A).2 _ hp.2.2)))
  exact Set.empty_ne_univ (inj ((same ∅).trans (same Set.univ).symm))

end LocalSwitch
end
end CantorSpace.NullPieces
