/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ObservableMarks
import LocaleLean.Integration.IntrinsicGDelta

/-! # Determining the observable family by marked null pieces

A determining set of null marks must cover, in the intrinsic sense of
generating the top bounded-join ideal. For a lower family this is also
sufficient. For an arbitrary cover, mark each piece cut by each bit.
-/

namespace CantorSpace.NullPieces
open SigmaSublocale NoAlarm Order
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X

/-- A proposed mark set forces the whole reconstruction. -/
def Covers (S : Set Piece) : Prop :=
  ∀ I : BoundedJoinIdeal Piece, S ⊆ I.val → I = ⊤

theorem covers_iff (S : Set Piece) :
    Covers S ↔ SupSet.sSup (Subtype.val '' S) = ⊤ := by
  constructor
  · intro h
    apply reconstruction.injective
    rw [reconstruction.map_top]
    exact h _ fun p hp => _root_.le_sSup (Set.mem_image_of_mem Subtype.val hp)
  intro h I sub
  obtain ⟨A, rfl⟩ := reconstruction.surjective I
  have le : SupSet.sSup (Subtype.val '' S) ≤ A := by
    apply _root_.sSup_le
    rintro _ ⟨p, hp, rfl⟩
    exact sub hp
  rw [top_unique (h.ge.trans le), reconstruction.map_top]

theorem countable_not_cover {S : Set Piece} (ct : S.Countable) : ¬ Covers S := by
  intro h
  have bad : randomValuation.outerSub (SupSet.sSup (Subtype.val '' S)) = 0 :=
    randomValuation.nullPieces_closed _ (by rintro _ ⟨p, _, rfl⟩; exact p.property)
      (ct.image _)
  rw [(covers_iff _).mp h, randomValuation.outerSub_top,
    SigmaValuation.IsProbabilityValuation.measure_top] at bad
  exact one_ne_zero bad

/-- Only the fair law is used to restrict the competing symmetries.
The marking condition itself involves just P. -/
def Determines (S : Set Piece) : Prop :=
  ∀ e : Piece ≃o Piece,
    (∀ Z, randomValuation.outerSub (extend e Z) = randomValuation.outerSub Z) →
    (∀ p ∈ S, e p = p) → family e = Set.range openSub

/-- For a noncover, continuum many families remain possible, even after
also specifying any finite collection of arbitrary sublocales. -/
theorem noncover_families {S : Set Piece} (miss : ¬ Covers S) {T : Set L} (fin : T.Finite) :
    ∃ e : Set ℕ → (Piece ≃o Piece), Function.Injective (family ∘ e) ∧
      ∀ t, (∀ Z, randomValuation.outerSub (extend (e t) Z) = randomValuation.outerSub Z) ∧
        (∀ p ∈ S, e t p = p) ∧ ∀ Z ∈ T, extend (e t) Z = Z := by
  have proper := mt (covers_iff S).mpr miss
  obtain ⟨e, inj, h⟩ := continuum_families (hasPatch_below proper fin)
  refine ⟨e, inj, fun t => ⟨(h t).1, fun p hp => ?_, fun Z hz => (h t).2 _ (.inr hz)⟩⟩
  apply Subtype.ext
  rw [← extend_piece]
  exact (h t).2 _ (.inl (_root_.le_sSup (Set.mem_image_of_mem Subtype.val hp)))

theorem Determines.covers {S : Set Piece} (h : Determines S) : Covers S := by
  by_contra miss
  obtain ⟨e, inj, he⟩ := noncover_families miss (Set.finite_empty)
  have all (t) : family (e t) = Set.range openSub := h _ (he t).1 (he t).2.1
  exact Set.empty_ne_univ (inj ((all ∅).trans (all Set.univ).symm))

theorem countable_not_determining {S : Set Piece} (ct : S.Countable) : ¬ Determines S :=
  fun h => countable_not_cover ct h.covers

/-- Countably many null marks per member of an arbitrary cover suffice. -/
def bitCut (p : Piece) (i : ℕ) : Piece :=
  ⟨p.val ⊓ openSub (bit i), randomValuation.nullPieces_lower inf_le_left p.property⟩

theorem Covers.bit_le {S : Set Piece} (cover : Covers S) (i : ℕ) (Y : L)
    (h : ∀ p ∈ S, (bitCut p i).val ≤ Y) : openSub (bit i) ≤ Y := by
  have le : SupSet.sSup (Subtype.val '' S) ≤ Y ⊔ closedSub (bit i) := by
    apply _root_.sSup_le
    rintro _ ⟨p, hp, rfl⟩
    exact (openSub_isCompl_closedSub _).le_sup_right_iff_inf_left_le.mpr (h p hp)
  exact (openSub_isCompl_closedSub _).left_le_iff.mpr (codisjoint_iff.mpr
    (top_unique (((covers_iff _).mp cover).ge.trans le)))

/-- Fixing the bit cuts recovers the entire lattice action. -/
theorem Covers.rigid {S : Set Piece} (cover : Covers S) (e : Piece ≃o Piece)
    (fix : ∀ p ∈ S, ∀ i, e (bitCut p i) = bitCut p i) :
    extend e = OrderIso.refl _ := by
  apply bits_determine
  intro i
  have fixed (p : Piece) (hp : p ∈ S) :
      extend e (bitCut p i).val = (bitCut p i).val := by rw [extend_piece, fix p hp]
  refine le_antisymm ((extend e).le_symm_apply.mp (cover.bit_le i _ fun p hp => ?_))
    (cover.bit_le i _ fun p hp => ?_)
  · rw [OrderIso.le_symm_apply, fixed _ hp]
    exact inf_le_right
  rw [← fixed _ hp]
  exact (extend e).monotone inf_le_right

theorem determines_iff_of_lower {S : Set Piece} (lower : IsLowerSet S) :
    Determines S ↔ Covers S := by
  refine ⟨Determines.covers, fun cover e _ fix => ?_⟩
  unfold family
  have sub (p : Piece) (i) : bitCut p i ≤ p := inf_le_left (a := p.val) (b := openSub (bit i))
  rw [cover.rigid e (fun p hp i => fix _ (lower (sub p i) hp))]
  rfl

theorem Covers.determines_cuts {S : Set Piece} (cover : Covers S) :
    Determines (Set.range (fun p : S × ℕ => bitCut p.1.val p.2)) := by
  intro e _ fix
  unfold family
  rw [cover.rigid e (fun p hp i =>
    fix _ (Set.mem_range_self ((⟨p, hp⟩, i) : S × ℕ)))]
  rfl

/-- A symmetry is encoded by countably many truth values. Images of
bits are complemented, hence Gδ. Each defining open has a basis code. -/
theorem symmetry_codes :
    ∃ code : (L ≃o L) → Set ℕ, Function.Injective code := by
  obtain ⟨b, basis⟩ := random_basis
  have g (f : L ≃o L) (i : ℕ) : IsGDelta (f (openSub (bit i))) :=
    gdelta_of_complemented random_fitted
      ⟨_, f.isCompl_iff.mp (openSub_isCompl_closedSub (bit i))⟩
  unfold IsGDelta at g
  choose U rep using g
  let code (f : L ≃o L) := {n : ℕ |
    b n.unpair.2.unpair.2 ≤ U f n.unpair.1 n.unpair.2.unpair.1}
  refine ⟨code, fun f g eq => ?_⟩
  have same (i j k : ℕ) : b k ≤ U f i j ↔ b k ≤ U g i j := by
    have e := Set.ext_iff.mp eq (Nat.pair i (Nat.pair j k))
    simpa only [code, Set.mem_ofPred_eq, Nat.unpair_pair] using e
  have agree (i j : ℕ) : U f i j = U g i j :=
    le_antisymm (basis _ _ fun k => (same i j k).mp) (basis _ _ fun k => (same i j k).mpr)
  have bits (i : ℕ) : f (openSub (bit i)) = g (openSub (bit i)) := by
    rw [rep f i, rep g i, show U f i = U g i from funext (agree i)]
  have e := bits_determine (f.trans g.symm) fun i => g.symm_apply_eq.mpr (bits i)
  apply OrderIso.ext
  funext Z
  exact g.symm_apply_eq.mp (DFunLike.congr_fun e Z)

/-- Candidate families with given marks and all numerical outer masses. -/
def Families (S : Set L) :=
  {A : Set L // ∃ e : Piece ≃o Piece, family e = A ∧
    (∀ Z, randomValuation.outerSub (extend e Z) = randomValuation.outerSub Z) ∧
    ∀ Z ∈ S, extend e Z = Z}

/-- The continuum bound is exact, even for unlabeled families. -/
theorem families_equiv {S : Set L} (patch : HasPatch S) :
    Nonempty (Families S ≃ Set ℕ) := by
  obtain ⟨e, inj, fixed⟩ := continuum_families patch
  obtain ⟨code, coded⟩ := symmetry_codes
  choose f hf _mass _marks using fun A : Families S => A.property
  apply Function.Embedding.antisymm
  · refine ⟨fun A => code (extend (f A)), fun A B h => ?_⟩
    have eq : f A = f B := symmetryEquiv.injective (coded h)
    exact Subtype.ext ((hf A).symm.trans ((congrArg family eq).trans (hf B)))
  exact ⟨fun t => ⟨family (e t), e t, rfl, fixed t⟩,
    fun _ _ h => inj (congrArg Subtype.val h)⟩

end
end CantorSpace.NullPieces
