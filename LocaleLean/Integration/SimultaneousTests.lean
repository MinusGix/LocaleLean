/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoinRegions
import LocaleLean.Integration.NullCantor

/-! # Finite versus countable simultaneous observability

Every finite list of complemented sublocales can be made clopen in a
single interpretation. The closed cover from the rare-block example
cannot even be made simultaneously open.
-/

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

theorem comap_open (A : SigmaSublocale X) (u : X) :
    comap A (openSub (Quotient.mk A u)) = openSub u ⊓ A := by
  apply SigmaSublocale.ext
  intro a b
  rw [openSub_inf_rel]
  exact Quotient.mk_eq_mk

end SigmaSublocale

namespace CantorSpace.NullPieces
open SigmaSublocale LocaleLean.Integration SigmaCompleteLattice NoAlarm Observable
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X

theorem nontrivial_clopen : ∃ U V : X, IsCompl (openSub U) (openSub V) ∧
    openSub U ≠ ⊥ ∧ openSub V ≠ ⊥ := by
  obtain ⟨f, cov⟩ := random_clopen_cover alarm
  obtain ⟨i, nz⟩ : ∃ i, openSub (f i).elt ≠ ⊥ := by
    by_contra! h
    apply alarm_split.1
    rw [← cov, openSub_σSup]
    exact bot_unique (SigmaSublocale.iSup_le _ _ fun j => (h j).le)
  have c : IsCompl (openSub (f i).elt) (openSub (f i).compl) :=
    IsCompl.of_eq (by rw [← openSub_inf, (f i).isCompl'.inf_eq_bot, openSub_bot])
      (by rw [← openSub_sup, (f i).isCompl'.sup_eq_top, openSub_top])
  refine ⟨_, _, c, nz, fun e => alarm_split.2.1 (top_unique ?_)⟩
  have top := c.left_unique (show IsCompl ⊤ (openSub (f i).compl) by rw [e]; exact isCompl_top_bot)
  exact top.ge.trans (openSub_mono ((le_σSup (fun j => (f j).elt) i).trans cov.le))

private theorem lift_open {A : X} (f : X ≃o (openSub A).Quotient) (u : X) :
    ∃ a : X, comap (openSub A) (f.sublocales (openSub u)) = openSub a := by
  rw [f.sublocales_open]
  induction f u using SigmaSublocale.Quotient.inductionOn
  rename_i v
  exact ⟨v ⊓ A, by rw [comap_open, openSub_inf]⟩

/-- In one fixed splitting, an open on each side pastes to an open. -/
theorem paste_opens : ∃ g : L × L ≃o L, ∀ u v : X,
    ∃ w : X, g (openSub u, openSub v) = openSub w := by
  obtain ⟨U, V, c, a, b⟩ := nontrivial_clopen
  obtain ⟨f⟩ := complemented_copy a ⟨_, c⟩
  obtain ⟨g⟩ := complemented_copy b ⟨_, c.symm⟩
  refine ⟨(f.sublocales.prodCongr g.sublocales).trans (SigmaSublocale.splitAt c).symm,
    fun u v => ?_⟩
  obtain ⟨x, hx⟩ := lift_open f u
  obtain ⟨y, hy⟩ := lift_open g v
  refine ⟨x ⊔ y, ?_⟩
  change comap (openSub U) (f.sublocales (openSub u)) ⊔
    comap (openSub V) (g.sublocales (openSub v)) = _
  rw [hx, hy, openSub_sup]

private theorem factors {A : L} (comp : IsComplemented A) (f : L ≃o L × L) :
    IsComplemented (f A).1 ∧ IsComplemented (f A).2 := by
  obtain ⟨B, c⟩ := comp
  have h := f.isCompl_iff.mp c
  exact ⟨⟨(f B).1, IsCompl.of_eq (congrArg Prod.fst h.inf_eq_bot)
    (congrArg Prod.fst h.sup_eq_top)⟩,
    ⟨(f B).2, IsCompl.of_eq (congrArg Prod.snd h.inf_eq_bot)
    (congrArg Prod.snd h.sup_eq_top)⟩⟩

/-- Every finite list of complemented regions can be moved into the opens. -/
theorem finite_open {ι : Type*} {S : Set ι} (fin : S.Finite) (a : ι → L)
    (comp : ∀ i ∈ S, IsComplemented (a i)) :
    ∃ e : L ≃o L, ∀ i ∈ S, ∃ u, e (a i) = openSub u := by
  induction S, fin using Set.Finite.induction_on generalizing a with
  | empty => exact ⟨OrderIso.refl _, by simp⟩
  | @insert j S _ _ ih =>
    have rest (i) (mem : i ∈ S) := comp i (Set.mem_insert_of_mem _ mem)
    obtain ⟨B, c⟩ := comp j (Set.mem_insert _ _)
    by_cases b : a j = ⊥
    · obtain ⟨e, h⟩ := ih a rest
      refine ⟨e, ?_⟩
      rintro i (rfl | hi)
      · exact ⟨⊥, by rw [b, e.map_bot, openSub_bot]⟩
      exact h i hi
    by_cases t : B = ⊥
    · have top := c.left_unique (show IsCompl ⊤ B by rw [t]; exact isCompl_top_bot)
      obtain ⟨e, h⟩ := ih a rest
      refine ⟨e, ?_⟩
      rintro i (rfl | hi)
      · exact ⟨⊤, by rw [top, e.map_top, openSub_top]⟩
      exact h i hi
    obtain ⟨f, eq⟩ := two_copies c b t
    obtain ⟨l, hl⟩ := ih (fun i => (f (a i)).1) (fun i hi => (factors (rest i hi) f).1)
    obtain ⟨r, hr⟩ := ih (fun i => (f (a i)).2) (fun i hi => (factors (rest i hi) f).2)
    obtain ⟨g, hg⟩ := paste_opens
    refine ⟨f.trans ((l.prodCongr r).trans g), ?_⟩
    rintro i hi
    change ∃ w, g (l (f (a i)).1, r (f (a i)).2) = openSub w
    rcases hi with rfl | hi
    · rw [eq, l.map_top, r.map_bot, ← openSub_top, ← openSub_bot]
      exact hg _ _
    obtain ⟨u, hu⟩ := hl i hi
    obtain ⟨v, hv⟩ := hr i hi
    rw [hu, hv]
    exact hg _ _


local notation "B" => Order.BoundedJoinIdeal Piece

/-- Admit both sides of every requested split, simultaneously. -/
theorem finite_clopen {S : Set B} (fin : S.Finite) (comp : ∀ I ∈ S, IsComplemented I) :
    ∃ T : Set B, IsFamily T ∧ S ⊆ T ∧ ∀ I ∈ S, ∃ J ∈ T, IsCompl I J := by
  classical
  let f := reconstruction.symm
  choose! d hd using comp
  have all : ∀ I ∈ S ∪ d '' S, IsComplemented (f I) := by
    rintro I (h | ⟨J, h, rfl⟩)
    · exact ⟨_, f.isCompl_iff.mp (hd I h)⟩
    exact ⟨_, f.isCompl_iff.mp (hd J h).symm⟩
  obtain ⟨e, he⟩ := finite_open (fin.union (fin.image d)) f all
  let g := e.symm.trans reconstruction
  have mem (I) (hi : I ∈ S ∪ d '' S) : I ∈ Set.range (g ∘ openSub) := by
    obtain ⟨u, eq⟩ := he I hi
    refine ⟨u, ?_⟩
    change reconstruction (e.symm (openSub u)) = I
    rw [← eq, e.symm_apply_apply]
    exact reconstruction.apply_symm_apply _
  exact ⟨_, (of_iso random_fitted g).family random_basis random_clopen_cover,
    fun I h => mem I (.inl h), fun I h => ⟨_, mem _ (.inr (Set.mem_image_of_mem d h)), hd I h⟩⟩

/-- The obstruction already occurs for the closed bounded-price patches
of a single integrable lower payoff. -/
theorem countable_obstruction : ∃ f : ℕ → B, (∀ i, IsComplemented (f i)) ∧
    ¬ ∃ T : Set B, IsFamily T ∧ ∀ i, f i ∈ T := by
  let F := boundedPatch RareBlocks.average
  let D := infiniteLocus RareBlocks.average
  obtain ⟨cover, ne, _, misses⟩ := RareBlocks.missed_by_cover
  refine ⟨reconstruction ∘ F, fun i =>
    ⟨_, reconstruction.isCompl_iff.mp (closedSub_isCompl_openSub _)⟩, ?_⟩
  rintro ⟨T, h, mem⟩
  have cov : (⨆ i, reconstruction (F i)) = ⊤ := by
    rw [← reconstruction.map_iSup, ← reconstruction.map_top]
    apply congrArg reconstruction
    rw [SigmaSublocale.iSup_eq_sSup] at cover
    exact cover
  have eq := h.local_join _ mem (reconstruction D)
  change reconstruction D ⊓ (⨆ i, reconstruction (F i)) =
    ⨆ i, reconstruction D ⊓ reconstruction (F i) at eq
  rw [cov, inf_top_eq] at eq
  apply ne
  apply reconstruction.injective
  rw [eq, reconstruction.map_bot]
  exact bot_unique (_root_.iSup_le fun i => by
    rw [← reconstruction.map_inf, show D ⊓ F i = ⊥ from misses i, reconstruction.map_bot])

end CantorSpace.NullPieces
