/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AllLogics
import LocaleLean.Integration.CommonEnvelope
import LocaleLean.Measure.BooleanTests

/-! # Which observable families recover prices? Which recover nullity?

The tests are purely order theoretic in the reconstructed lattice.
Assume it has *some* faithful finite fitted presentation. The competing
logic can be arbitrary. On every such logic there is already a unique
finite cocontinuous extension for the restricted prices.
-/

open SigmaSublocale (IsFitted openSub closedSub)
open SigmaValuation

namespace Observable
variable {L : Type*} [CompleteLattice L]

/-- Every complemented region below all proposed neighborhoods
of z must already be below z. -/
def ReflectsAt (S : Set L) (z : L) : Prop :=
  ∀ c, IsComplemented c → (∀ u ∈ S, z ≤ u → c ≤ u) → c ≤ z

def ReflectsNulls (S : Set L) : Prop := ∀ z, Order.IsRare z → ReflectsAt S z

def ReflectsPrices (S : Set L) : Prop := ∀ z, ReflectsAt S z

theorem FittedFamily.reflects {S : Set L} (h : FittedFamily S) : ReflectsPrices S :=
  fun z c _ => h z c

theorem ReflectsPrices.reflectsNulls {S : Set L} (h : ReflectsPrices S) : ReflectsNulls S :=
  fun z _ => h z

end Observable

namespace SigmaSublocale
variable {Y : Type*} [SigmaFrame Y]

/-- The fitted hull, with no assumption on the base. -/
def fittedHull (Z : SigmaSublocale Y) :=
  InfSet.sInf {W | ∃ u, Z ≤ openSub u ∧ W = openSub u}

theorem le_fittedHull_iff (C Z : SigmaSublocale Y) :
    C ≤ fittedHull Z ↔ ∀ u, Z ≤ openSub u → C ≤ openSub u :=
  ⟨fun h u hu => h.trans (_root_.sInf_le ⟨u,hu,rfl⟩),
    fun h => _root_.le_sInf (by rintro _ ⟨u,hu,rfl⟩; exact h u hu)⟩

theorem le_fittedHull (Z : SigmaSublocale Y) : Z ≤ fittedHull Z :=
  (le_fittedHull_iff Z Z).mpr fun _ le => le

end SigmaSublocale

namespace SigmaValuation
open SigmaSublocale Observable
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]

theorem IsCocontinuous.hull_price {ν : SigmaValuation (SigmaSublocale Y)}
    (h : ν.IsCocontinuous) (Z : SigmaSublocale Y) :
    ν.onOpens.outerSub Z = ν (fittedHull Z) := by
  let S := {W | ∃ u, Z ≤ openSub u ∧ W = openSub u}
  have dir : DirectedOn (· ≥ ·) S := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    exact ⟨_,⟨u ⊓ v,by rw [openSub_inf]; exact le_inf hu hv,(openSub_inf u v).symm⟩,
      inf_le_left,inf_le_right⟩
  have ne : S.Nonempty := ⟨_,⊤,by rw [openSub_top]; exact le_top,rfl⟩
  refine le_antisymm (le_trans ?_ (h S dir ne).ge)
    (_root_.le_iInf₂ fun u hu => ν.mono (_root_.sInf_le ⟨u,hu,rfl⟩))
  apply _root_.le_iInf₂
  rintro _ ⟨u,hu,rfl⟩
  exact ν.onOpens.outerSub_le_of_le hu

variable (μ : SigmaValuation X) [μ.IsFiniteValuation] (fit : IsFitted X)
  (f : SigmaSublocale Y ≃o SigmaSublocale X)

theorem reindexed_cocontinuous :
    ((μ.outerSubValuation fit).reindex f).IsCocontinuous :=
  IsCocontinuous.reindex f ((finiteLawEquiv fit ⟨μ,inferInstance⟩).property.2 :
    (μ.outerSubValuation fit).IsCocontinuous)

/-- Always valid, even when the receiving logic is nonfitted. -/
theorem along_fittedHull (Z : SigmaSublocale Y) :
    (μ.along fit f).outerSub Z = μ.outerSub (f (fittedHull Z)) :=
  (μ.reindexed_cocontinuous fit f).hull_price Z

theorem along_ordinary_iff :
    (∀ Z, (μ.along fit f).outerSub Z = μ.outerSub (f Z)) ↔
      (μ.along fit f).ApproximateComplements := by
  have : ((μ.outerSubValuation fit).reindex f).IsFiniteValuation :=
    ⟨ne_top_of_le_ne_top (μ.measure_ne_top _) (μ.outerSub_le_top _)⟩
  exact (μ.reindexed_cocontinuous fit f).ordinary_iff

variable (faith : Random.IsFaithful μ)
include fit faith

/-- On nested regions, price equality just says they contain the
same complemented parts. -/
theorem outer_eq_iff_complemented {A B : SigmaSublocale X} (le : A ≤ B) :
    μ.outerSub B = μ.outerSub A ↔ ∀ C, IsComplemented C → C ≤ B → C ≤ A := by
  rw [μ.outer_eq_iff_cuts fit le]
  constructor
  · intro h C c sub
    apply fit
    intro u m
    exact (openSub_isCompl_closedSub u).le_left_iff.mpr (disjoint_iff.mpr
      ((Random.null_iff_no_complemented μ fit faith _).mp (h u m) _
        (inf_le_inf_right _ sub) (c.inf ⟨_,closedSub_isCompl_openSub u⟩)))
  intro h u m
  apply (Random.null_iff_no_complemented μ fit faith _).mpr
  intro C sub c
  exact bot_unique ((le_inf ((h C c (sub.trans inf_le_left)).trans m)
    (sub.trans inf_le_right)).trans (openSub_inf_closedSub_eq_bot u).le)

variable {L : Type*} [CompleteLattice L] (e : L ≃o SigmaSublocale X)
  (g : SigmaSublocale Y ≃o L)

/-- Local recovery by an abstract family of observables. -/
theorem along_eq_iff (Z : SigmaSublocale Y) :
    (μ.along fit (g.trans e)).outerSub Z = μ.outerSub (e (g Z)) ↔
      ReflectsAt (Set.range (g ∘ openSub)) (g Z) := by
  rw [μ.along_fittedHull,OrderIso.trans_apply,μ.outer_eq_iff_complemented fit faith
    (e.monotone (g.monotone (le_fittedHull Z)))]
  constructor
  · rintro h C ⟨D,c⟩ sub
    apply e.le_iff_le.mp
    refine h _ ⟨_,e.isCompl_iff.mp c⟩ (e.monotone ?_)
    apply g.symm.le_iff_le.mp
    rw [g.symm_apply_apply]
    exact (le_fittedHull_iff _ _).mpr fun u l =>
      g.symm_apply_le.mpr (sub _ (Set.mem_range_self u) (g.monotone l))
  rintro h C ⟨D,c⟩ sub
  obtain ⟨A,rfl⟩ := (g.trans e).surjective C
  obtain ⟨B,rfl⟩ := (g.trans e).surjective D
  refine e.monotone (h _ ⟨_,e.isCompl_iff.mpr c⟩ ?_)
  rintro _ ⟨u,rfl⟩ l
  exact g.monotone ((le_fittedHull_iff _ _).mp ((g.trans e).le_iff_le.mp sub) _
    (g.le_iff_le.mp l))

theorem along_prices_iff :
    (∀ Z, (μ.along fit (g.trans e)).outerSub Z = μ.outerSub (e (g Z))) ↔
      ReflectsPrices (Set.range (g ∘ openSub)) := by
  simp_rw [μ.along_eq_iff fit faith e g]
  exact ⟨fun h z => by obtain ⟨Z,rfl⟩ := g.surjective z; exact h Z,fun h _ => h _⟩

theorem along_nulls_iff :
    (∀ Z, (μ.along fit (g.trans e)).outerSub Z = 0 ↔ μ.outerSub (e (g Z)) = 0) ↔
      ReflectsNulls (Set.range (g ∘ openSub)) := by
  constructor
  · intro h z rare
    obtain ⟨Z,rfl⟩ := g.surjective z
    have k := (Random.null_iff_rare μ fit faith _).mpr ((Order.IsRare.map_iff e _).mpr rare)
    exact (μ.along_eq_iff fit faith e g Z).mp (((h Z).mpr k).trans k.symm)
  intro h Z
  constructor
  · rw [μ.along_fittedHull]
    exact fun zero => bot_unique ((μ.outerSub_mono ((g.trans e).monotone
      (le_fittedHull Z))).trans zero.le)
  intro z
  have rare := (Order.IsRare.map_iff e _).mp ((Random.null_iff_rare μ fit faith _).mp z)
  exact ((μ.along_eq_iff fit faith e g Z).mpr (h _ rare)).trans z

omit [μ.IsFiniteValuation] fit faith in
theorem hull_outer (ν : SigmaValuation Y) (Z : SigmaSublocale Y) :
    ν.outerSub (fittedHull Z) = ν.outerSub Z :=
  le_antisymm (_root_.le_iInf₂ fun u hu => ν.outerSub_le_of_le
    ((le_fittedHull_iff _ _).mp le_rfl u hu)) (ν.outerSub_mono (le_fittedHull Z))

/-- Allowing an unrelated law cannot help with failed null recovery. -/
theorem null_criterion :
    (∃ ν : SigmaValuation Y, ∀ Z, ν.outerSub Z = 0 ↔ μ.outerSub (e (g Z)) = 0) ↔
      ReflectsNulls (Set.range (g ∘ openSub)) := by
  rw [← μ.along_nulls_iff fit faith e g]
  refine ⟨?_,fun k => ⟨_,k⟩⟩
  rintro ⟨ν,h⟩ Z
  rw [μ.along_fittedHull,OrderIso.trans_apply,← h,ν.hull_outer,h]

theorem price_criterion :
    (∃! ν : SigmaValuation Y, ∀ Z, ν.outerSub Z = μ.outerSub (e (g Z))) ↔
      ReflectsPrices (Set.range (g ∘ openSub)) := by
  have uniq (ν : SigmaValuation Y) (k : ∀ Z, ν.outerSub Z = μ.outerSub (e (g Z))) :
      ν = μ.along fit (g.trans e) := SigmaValuation.ext fun u =>
    (ν.outerSub_openSub u).symm.trans (k _)
  rw [← μ.along_prices_iff fit faith e g]
  constructor
  · rintro ⟨ν,k,_⟩
    rwa [← uniq ν k]
  exact fun k => ⟨_,k,uniq⟩

/-- If one faithful price is recovered, all finite prices are recovered. -/
theorem ReflectsPrices.all_laws
    (h : ReflectsPrices (Set.range (g ∘ openSub)))
    (ν : SigmaValuation X) [ν.IsFiniteValuation] (Z : SigmaSublocale Y) :
    (ν.along fit (g.trans e)).outerSub Z = ν.outerSub (e (g Z)) := by
  have eq := (μ.along_prices_iff fit faith e g).mpr h Z
  rw [μ.along_fittedHull] at eq
  rw [ν.along_fittedHull]
  exact μ.outer_eq_of_ran_le fit ((g.trans e).monotone (le_fittedHull Z)) eq ν
    (by rw [(Random.ran_eq_top_iff μ fit).mpr faith]; exact le_top)

end SigmaValuation
