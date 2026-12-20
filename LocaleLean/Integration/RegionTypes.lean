/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullSize
import LocaleLean.Integration.CoinRegions
import Mathlib.SetTheory.Cardinal.Continuum

/-! # Many pairwise nonisomorphic internal lattices

A countable basis of the ambient frame, transported to one fixed
internal lattice, is a countable sequence of complemented elements.
There are at most continuum many such sequences. Thus the large
family of dense, non-isolable nulls cannot be accounted for by
different embeddings of just a few abstract types.
-/

namespace Observable.LocalLaws
open SigmaCompleteLattice
variable {X L : Type*} [SigmaFrame X] [CompleteLattice L] {o p : X → L}

/-- The images of basis elements determine a map with the local join law. -/
theorem ext_basis (h : LocalLaws o) (k : LocalLaws p) {b : ℕ → X}
    (basis : ∀ x y : X, (∀ i, b i ≤ x → b i ≤ y) → x ≤ y)
    (agree : ∀ i, o (b i) = p (b i)) : o = p := by
  classical
  funext x
  let f (i : ℕ) := if b i ≤ x then b i else ⊥
  have eq : x = σSup f := by
    refine le_antisymm (basis x _ fun i le => ?_) (σSup_le _ _ fun i => ?_)
    · exact (show b i = f i by simp [f,le]).le.trans (le_σSup _ _)
    unfold f
    split <;> first | assumption | exact bot_le
  have same (i : ℕ) : o (f i) = p (f i) := by
    unfold f
    split
    · exact agree _
    rw [h.bot, k.bot]
  rw [eq, ← top_inf_eq (o _), h.join, ← top_inf_eq (p _), k.join]
  exact iSup_congr fun i => by rw [same]

end Observable.LocalLaws

namespace SigmaSublocale
open Observable
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]

/-- Sublocales of X having a given abstract lattice of internal regions. -/
abbrev Copies (X : Type*) [SigmaFrame X] (Y : Type*) [SigmaFrame Y] :=
  {Z : SigmaSublocale X // Nonempty (SigmaSublocale Z.Quotient ≃o SigmaSublocale Y)}

/-- For a fixed countably based fitted target, at most continuum many
regions of a countably based source have that internal lattice. -/
theorem copies_bound (bx : SigmaFrame.HasCountableBasis X)
    (by' : SigmaFrame.HasCountableBasis Y) (fit : IsFitted Y) :
    Nonempty (Copies X Y ↪ Set ℕ) := by
  classical
  obtain ⟨b,hb⟩ := bx
  obtain ⟨c,hc⟩ := by'
  let g (Z : Copies X Y) := Classical.choice Z.property
  let π (Z : Copies X Y) := Quotient.mkHom Z.val
  let test (Z : Copies X Y) (a : X) := g Z (openSub (π Z a))
  have laws (Z) : LocalLaws (test Z) := (open_laws.comp (π Z)).transport (g Z)
  have rel (Z : Copies X Y) (a b : X) : Z.val.rel a b ↔ test Z a = test Z b := by
    unfold test
    rw [OrderIso.apply_eq_iff_eq, le_antisymm_iff, openSub_le_openSub_iff,
      openSub_le_openSub_iff, ← le_antisymm_iff]
    exact Quotient.mk_eq_mk.symm
  have exacts (Z : Copies X Y) (i : ℕ) : IsGDelta (test Z (b i)) :=
    gdelta_of_complemented fit ⟨_, (g Z).isCompl_iff.mp (openSub_isCompl_closedSub _)⟩
  unfold IsGDelta at exacts
  choose U eq using exacts
  let code (Z : Copies X Y) := {n : ℕ |
    c n.unpair.2.unpair.2 ≤ U Z n.unpair.1 n.unpair.2.unpair.1}
  refine ⟨⟨code, ?_⟩⟩
  intro A B h
  have same (i j k : ℕ) : c k ≤ U A i j ↔ c k ≤ U B i j := by
    simpa only [code, Set.mem_ofPred_eq, Nat.unpair_pair] using
      Set.ext_iff.mp h (Nat.pair i (Nat.pair j k))
  have match_open (i j) : U A i j = U B i j :=
    le_antisymm (hc _ _ fun k => (same i j k).mp) (hc _ _ fun k => (same i j k).mpr)
  have match_test : test A = test B :=
    (laws A).ext_basis (laws B) hb (fun i => by rw [eq, eq B, funext (match_open i)])
  exact Subtype.ext (SigmaSublocale.ext fun a b => by rw [rel, rel B, match_test])

end SigmaSublocale

namespace CantorSpace.NullPieces.BlockCodes
open Cardinal LocaleLean.Integration NoAlarm
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "Codes" => Set (Set ℕ)

private def similar : Setoid Codes where
  r a b := Nonempty (SigmaSublocale (encode a).Quotient ≃o SigmaSublocale (encode b).Quotient)
  iseqv := ⟨fun _ => ⟨OrderIso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Each isomorphism type has at most continuum many codes, so there
are at least 2^continuum different types. -/
private theorem many : Nonempty (Codes ↪ Quotient similar) := by
  classical
  let q := @Quotient.mk _ similar
  let r (t : Quotient similar) := encode t.out
  let code (t : Quotient similar) := Classical.choice (SigmaSublocale.copies_bound
    random_basis (random_basis.quotient (r t)) (Conditioning.fitted_quotient random_fitted (r t)))
  let copy (a : Codes) : SigmaSublocale.Copies X (r (q a)).Quotient :=
    ⟨encode a, @Quotient.exact _ similar _ _ (q a).out_eq.symm⟩
  let g (a : Codes) := (q a, code (q a) (copy a))
  have det (t u : Quotient similar) (x : SigmaSublocale.Copies X (r t).Quotient)
      (y : SigmaSublocale.Copies X (r u).Quotient)
      (eq : (t, code t x) = (u, code u y)) : x.val = y.val := by
    obtain ⟨rfl,k⟩ := Prod.mk.inj eq
    rw [(code t).injective k]
  have inj : Function.Injective g := fun a b h => embedding.injective
    (Subtype.ext (det _ _ (copy a) (copy b) h))
  have le := Cardinal.mk_le_of_injective inj
  simp only [Cardinal.mk_prod, Cardinal.lift_id] at le
  have big : #(Set ℕ) < #Codes := by
    rw [Cardinal.mk_set (α := Set ℕ)]
    exact Cardinal.cantor _
  have lo : ℵ₀ ≤ #(Set ℕ) := Cardinal.mk_set_nat.symm ▸ Cardinal.aleph0_le_continuum
  exact (Cardinal.le_def _ _).mp ((le_max_iff.mp
    (le.trans (Cardinal.mul_le_max_of_aleph0_le_right lo))).resolve_right big.not_ge)

/-- Even inside a single null region without any nonempty Gδ,
there are 2^continuum dense null regions with pairwise nonisomorphic
internal sublocale lattices. -/
theorem distinct_types :
    ∃ f : Codes → ↥Regions, (∀ a, (f a).val ≤ universal) ∧
      ∀ a b, a ≠ b → ¬ Nonempty (Set.Iic (f a).val ≃o Set.Iic (f b).val) := by
  obtain ⟨e⟩ := many
  refine ⟨fun a => denseEmbedding (e a).out, fun _ => encode_le _, ?_⟩
  rintro a b ne ⟨i⟩
  apply ne
  apply e.injective
  refine (e a).out_eq.symm.trans ((Quotient.sound ?_).trans (e b).out_eq)
  exact ⟨(SigmaSublocale.comapOrderIso (encode (e a).out)).trans (i.trans
    (SigmaSublocale.comapOrderIso (encode (e b).out)).symm)⟩

/-- In particular the logics of these regions are pairwise nonisomorphic. -/
theorem distinct_logics :
    ∃ f : Codes → ↥Regions, (∀ a, (f a).val ≤ universal) ∧
      ∀ a b, a ≠ b → ¬ Nonempty ((f a).val.Quotient ≃o (f b).val.Quotient) := by
  obtain ⟨f,le,h⟩ := distinct_types
  refine ⟨f, le, ?_⟩
  rintro a b ne ⟨e⟩
  exact h a b ne ⟨(SigmaSublocale.comapOrderIso _).symm.trans
    (e.sublocales.trans (SigmaSublocale.comapOrderIso _))⟩

end
end CantorSpace.NullPieces.BlockCodes
