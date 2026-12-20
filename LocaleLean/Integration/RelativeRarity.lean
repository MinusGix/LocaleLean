/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegularMeets
import LocaleLean.Integration.IntervalFilters

/-! # Rarity in a countable meet of regular regions

There are two distinct uses of the covering theorem. Rarity is
closed under countable joins inside such a meet. If the meet is
null then no nonempty relatively rare part is countably testable.
-/

open Order
namespace Order
variable {L : Type*} [Coframe L] {A B C Y T : L} {ι κ : Type*}

theorem rareAt_iic (T : Set.Iic Y) : IsRare T ↔ RareAt Y T.val := by
  constructor
  · intro h U l
    let V : Set.Iic Y := ⟨Y ⊓ U,inf_le_left⟩
    have g : (⊤ : Set.Iic Y) ≤ T ⊔ V := by
      change Y ≤ T.val ⊔ (Y ⊓ U)
      rw [sup_inf_left]
      exact le_inf le_sup_right l
    exact (show Y ≤ Y ⊓ U from h V g).trans inf_le_right
  exact fun h W l => (show Y ≤ W.val from h W.val l)

theorem regularMeet_tests (r : RegularMeet ℕ Y) (h : RelativeTests A Y) :
    RegularMeet ℕ A := by
  obtain ⟨R,k,rfl⟩ := r
  obtain ⟨C,c,rfl⟩ := h
  exact ⟨fun i => R i ⊓ C i,fun i => regular_cut (k i) (c i),iInf_inf_eq.symm⟩

theorem RareAt.cover_failures (b : ComplementedBasis L) (t : RareAt Y A)
    (C D : ℕ → L) (k : ∀ i, IsCompl (C i) (D i)) (e : A = Y ⊓ ⨅ i, C i) :
    Y ≤ ⨆ i, Y ⊓ D i := by
  apply b
  rintro V ⟨W,c⟩ u
  apply t
  apply c.symm.le_sup_right_iff_inf_left_le.mpr
  rw [e]
  refine le_inf inf_le_left (le_iInf fun i => (k i).le_left_iff.mpr ?_)
  rw [disjoint_iff,inf_right_comm]
  exact (c.disjoint.mono_left ((iSup_le_iff.mp u) i)).eq_bot

/-- If countable unions of pieces of Y rare at A remain rare there,
then a relatively rare countable test A inside Y vanishes. -/
theorem RareAt.test_empty (b : ComplementedBasis L) (t : RareAt Y A)
    (l : RelativeTests A Y)
    (h : ∀ T : ℕ → L, (∀ i, T i ≤ Y) → (∀ i, RareAt A (T i)) → RareAt A (⨆ i, T i)) :
    A = ⊥ := by
  have u := l.le
  obtain ⟨C,p,e⟩ := l
  choose B k using p
  have m := t.cover_failures b C B k e
  have d (i) : Disjoint A (Y ⊓ B i) :=
    (k i).disjoint.mono (e.le.trans (inf_le_right.trans (_root_.iInf_le C i))) inf_le_right
  have w := h (fun i => Y ⊓ B i) (fun _ => inf_le_left) (fun i B l => by
    have q := inf_le_inf_right A l
    rw [inf_sup_right,(d i).symm.eq_bot,bot_sup_eq,inf_idem] at q
    exact q.trans inf_le_left)
  exact bot_unique (w ⊥ ((u.trans m).trans le_sup_left))

/-- The definition uses only the order of the interval below Y. -/
def rareParts (Y : L) : Set L := {x | x ≤ Y ∧ RareAt Y x}

theorem rareParts_lower (Y : L) : IsLowerSet (rareParts Y) :=
  fun _ _ l h => ⟨l.trans h.1,h.2.down l⟩

theorem rareParts_bot (Y : L) : ⊥ ∈ rareParts Y :=
  ⟨bot_le,fun _ h => by simpa using h⟩

end Order

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
open scoped ENNReal
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [μ.IsFiniteValuation]
  (f : Random.IsFaithful μ) (g : ClopenGenerated X)
  (a : ∀ Y : SigmaSublocale X, ¬ IsAtom Y) (b : SigmaFrame.HasCountableBasis X)
local notation "L" => SigmaSublocale X
local notation "D" => (fun u : X => clearCongr (SigmaIdeal.principal u))


variable {Y A : SigmaSublocale X}
include f g b

/-- Rarity relative to Y is preserved by countable joins of
ambient null regions, even for regions extending outside Y. -/
theorem join_rare (r : RegularMeet ℕ Y)
    (T : ℕ → L) (t : ∀ i, μ.outerSub (T i) = 0) (h : ∀ i, RareAt Y (T i)) :
    RareAt Y (⨆ i, T i) := by
  apply (rareAt_iff_noCut (basis_regions X)).mpr
  rintro ⟨C,c,l,n⟩
  have a := r.cut c
  obtain ⟨R,k,e⟩ := a
  obtain ⟨i,p⟩ := cut_of_cover f g b R k T t (e ▸ n) (e ▸ l)
  rw [← e] at p
  exact (rareAt_iff_noCut (basis_regions X)).mp ((h i).cut (basis_regions X) c) p

theorem rareParts_closed (r : RegularMeet ℕ Y) (S : Set L) (s : S ⊆ rareParts Y)
    (c : S.Countable) : SupSet.sSup S ∈ rareParts Y := by
  obtain ⟨T,e⟩ := (c.insert ⊥).exists_eq_range (Set.insert_nonempty _ _)
  have m (i) : T i ∈ rareParts Y :=
    Set.insert_subset (rareParts_bot _) s (e.symm ▸ Set.mem_range_self i)
  have cost (i) : μ.outerSub (T i) = 0 :=
    (Random.null_iff_rare μ (Conditioning.fitted_of_clopens g) f _).mpr
      ((m i).2.rare_of_le (basis_regions X) (m i).1)
  refine ⟨_root_.sSup_le fun _ a => (s a).1,?_⟩
  have k := join_rare f g b r T cost fun i => (m i).2
  rwa [← _root_.sSup_range,← e,sSup_insert,bot_sup_eq] at k

theorem rare_test_empty (r : RegularMeet ℕ Y) (z : μ.outerSub Y = 0)
    (t : RareAt Y A) (l : RelativeTests A Y) : A = ⊥ := by
  exact t.test_empty (basis_regions X) l fun T h =>
    join_rare f g b (regularMeet_tests r l) T fun i => μ.nullPieces_lower (h i) z

end SigmaValuation.RegularAvoidance
end
