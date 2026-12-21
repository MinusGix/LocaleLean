/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NoExactReconstruction
import LocaleLean.Integration.CountableCoverElements
import LocaleLean.Integration.NullSize

/-! # Two disjoint orders of the least possible size recover all regions

The elements admitting countable subcovers contain no nonempty exact
part. This order has the size of the continuum, like the order of exact
exceptions. Each determines the entire lattice. Even linearly ordered
coordinates need at least that many to reflect the region order.
-/

namespace CantorSpace.NullPieces
open Order SigmaValuation LocaleLean.Integration NoAlarm ProbabilityAlgebra BlockCodes
open SigmaSublocale (openSub withoutExact)
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X

abbrev CoverPiece := CoverElement L

def fromCovers : L ≃o CountableJoinIdeal CoverPiece := random_basis.generated.recover

theorem cover_no_exact (k : CoverPiece) : k.val ∈ withoutExact X :=
  k.property.mem (SigmaSublocale.withoutExact_lower X)
    (SigmaSublocale.withoutExact_closed random_clopen_cover random_basis randomValuation_faithful)
    ((FiniteLaw.withoutExact_join (μ := fair.finite) strict random_clopen_cover random_basis).trans
      all_null_join_top)

theorem cover_null (k : CoverPiece) : randomValuation.outerSub k.val = 0 :=
  noExact_null ⟨_,cover_no_exact k⟩

theorem exact_below_cover (k : CoverPiece) {G : L} (e : G.IsGDelta) (l : G ≤ k.val) : G = ⊥ :=
  cover_no_exact k G l e

theorem cover_codes : Nonempty (CoverPiece ↪ Set ℕ) := by
  have r (k : CoverPiece) := SigmaSublocale.clear_sequence k.property random_basis
  obtain ⟨f⟩ := open_codes
  choose u v using r
  let code (k : CoverPiece) := {n : ℕ | n.unpair.2 ∈ f (u k n.unpair.1)}
  refine ⟨⟨code,fun A B h => ?_⟩⟩
  have same : u A = u B := by
    funext i
    apply f.injective
    ext j
    simpa only [code,Set.mem_ofPred_eq,Nat.unpair_pair] using Set.ext_iff.mp h (Nat.pair i j)
  apply Subtype.ext
  rw [v A,v B,same]

/-- One chain coordinate can distinguish at most one diagonal failure. -/
theorem separating_lower {ι : Type*} {C : ι → Type*} [∀ i, LinearOrder (C i)]
    (p : ∀ i, L → C i) (m : ∀ i, Monotone (p i))
    (d : ∀ A B, (∀ i, p i A ≤ p i B) → A ≤ B) : Nonempty (Set ℕ ↪ ι) := by
  have r (s : Set ℕ) : ∃ i, p i (openSub (alarmFor (chosen s))) < p i (core (chosen s)) := by
    by_contra! t
    exact core_not_le _ (d _ _ t)
  choose i h using r
  refine ⟨⟨i,fun s t e => ?_⟩⟩
  by_contra n
  have b := h s
  rw [e] at b
  exact (h t).not_ge ((m _ (core_separated (Ne.symm n))).trans
    (b.le.trans (m _ (core_separated n))))

theorem cover_size : Nonempty (CoverPiece ≃ Set ℕ) := by
  obtain ⟨upper⟩ := cover_codes
  classical
  let p (k : CoverPiece) (A : L) : ℕ := if k.val ≤ A then 1 else 0
  have m (k : CoverPiece) : Monotone (p k) := by
    intro A B h
    by_cases a : k.val ≤ A
    · simp [p,a,a.trans h]
    simp [p,a]
  have d (A B : L) (h : ∀ k, p k A ≤ p k B) : A ≤ B := by
    apply random_basis.generated
    intro k g l
    by_contra t
    simpa [p,l,t] using h ⟨k,g⟩
  obtain ⟨lower⟩ := separating_lower (C := fun _ => ℕ) p m d
  exact Function.Embedding.antisymm upper lower

theorem noExact_size : Nonempty (NoExactPiece ≃ Set (Set ℕ)) := by
  obtain ⟨u⟩ := region_codes
  exact Function.Embedding.antisymm
    ⟨fun Z => u Z.val,fun _ _ e => Subtype.ext (u.injective e)⟩
    ⟨fun S => ⟨encode S,fun _ l g => universal_no_gdelta (l.trans (encode_le S)) g⟩,
      fun _ _ e => (encode_le_iff _ _).mp (congrArg Subtype.val e).le |>.antisymm
        ((encode_le_iff _ _).mp (congrArg Subtype.val e).ge)⟩

end
end CantorSpace.NullPieces
