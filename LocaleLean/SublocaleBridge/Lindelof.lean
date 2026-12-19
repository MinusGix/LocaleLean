/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SublocaleBridge
import LocaleLean.SigmaSublocale.Lindelof
import LocaleLean.SublocaleBridge.ClosedOpen
import LocaleLean.SigmaFrame.Lindelofification

/-!
# Lemma 4.18, implication 3 ⇒ 1

Under the hypothesis `IsℂL_eq_ℂκL α := Function.Surjective Sublocale.toSigmaSublocale`,
the frame `(Sublocale α)ᵒᵈ` is σ-Lindelöf.

**Strategy.** `Sublocale.toSigmaSublocale` is
* **Injective** — every σ-frame congruence uniquely determines its underlying
  nucleus, which uniquely determines the Mathlib `Sublocale`.
* **Monotone** — from the composition identity `j_Y ∘ j_{Y'} = j_Y` when
  `Y ⊆ Y'` (Sublocale order), plus `Sublocale.toNucleus` antitone.

Together with hypothesis 3 (surjectivity), this yields an `OrderIso`
`Sublocale α ≃o SigmaSublocale α`, and `Frame.IsLindelof` transports across.
-/

universe u

variable {α : Type u} [Order.Frame α]

namespace Nucleus

/-- Composition identity for nuclei: if `n ≥ m` pointwise (i.e., `n`'s sublocale
is ⊆ `m`'s sublocale), then `n ∘ m = n`. -/
theorem comp_eq_self_of_le {n m : Nucleus α} (h : m ≤ n) (x : α) :
    n (m x) = n x := by
  refine le_antisymm ?_ (n.monotone (NucleusClass.le_apply x m))
  calc n (m x) ≤ n (n x) := n.monotone (h x)
    _ ≤ n x := NucleusClass.idempotent x n

/-- `Nucleus.toSigmaSublocale` is antitone: bigger nucleus (pointwise) gives
a σ-congruence with more related pairs (= *smaller* in our SigmaSublocale
order). -/
theorem toSigmaSublocale_antitone {n m : Nucleus α} (h : n ≤ m) :
    toSigmaSublocale m ≤ toSigmaSublocale n := by
  intro a b hab
  -- hab : n.toSigmaSublocale.rel a b, i.e., n a = n b.
  -- Want: m.toSigmaSublocale.rel a b, i.e., m a = m b.
  -- Use comp_eq_self_of_le: m (n x) = m x.
  change n a = n b at hab
  show m a = m b
  rw [← comp_eq_self_of_le h a, ← comp_eq_self_of_le h b, hab]

end Nucleus

namespace Sublocale

variable [Order.Frame α]

/-- `Sublocale.toSigmaSublocale` is monotone: composition of antitone `toNucleus`
and antitone `Nucleus.toSigmaSublocale`. -/
theorem toSigmaSublocale_mono {Y Z : Sublocale α} (h : Y ≤ Z) :
    toSigmaSublocale Y ≤ toSigmaSublocale Z := by
  -- toSigmaSublocale = Nucleus.toSigmaSublocale ∘ toNucleus.
  -- Y ≤ Z ↔ Z.toNucleus ≤ Y.toNucleus (toNucleus_le_toNucleus flipped).
  have hnuc : Z.toNucleus ≤ Y.toNucleus :=
    (toNucleus_le_toNucleus (S := Z) (T := Y)).mpr h
  exact Nucleus.toSigmaSublocale_antitone hnuc

/-- `Sublocale.toSigmaSublocale` is injective: two sublocales with the same
σ-congruence have the same nucleus on every element, hence the same fixed-point
set. -/
theorem toSigmaSublocale_injective :
    Function.Injective (toSigmaSublocale (α := α)) := by
  intro Y Z h
  -- toSigmaSublocale Y = toSigmaSublocale Z means j_Y and j_Z have the same
  -- kernel relation. For nuclei on a frame, the relation determines the
  -- nucleus: j(x) = max class of x. We derive j_Y = j_Z, then Y = Z.
  have hrel : ∀ a b : α, Y.toNucleus a = Y.toNucleus b ↔ Z.toNucleus a = Z.toNucleus b := by
    intro a b
    rw [SigmaSublocale.ext_iff] at h
    exact h a b
  -- j_Y(x) is the smallest element equivalent to x (in its class) that is ≥ x.
  -- For any x: (x, j_Y x) ∈ rel_{j_Y}, so (x, j_Y x) ∈ rel_{j_Z}. Hence
  --   j_Z x = j_Z (j_Y x) ≥ j_Y x (idempotence + inflationary chain).
  have h1 : ∀ x, Z.toNucleus x = Z.toNucleus (Y.toNucleus x) := fun x =>
    (hrel x (Y.toNucleus x)).mp
      ((Y.toNucleus.monotone (NucleusClass.le_apply x Y.toNucleus)).antisymm
        (NucleusClass.idempotent x Y.toNucleus))
  have h2 : ∀ x, Y.toNucleus x = Y.toNucleus (Z.toNucleus x) := fun x =>
    (hrel x (Z.toNucleus x)).mpr
      ((Z.toNucleus.monotone (NucleusClass.le_apply x Z.toNucleus)).antisymm
        (NucleusClass.idempotent x Z.toNucleus))
  -- From h1: j_Z x = j_Z (j_Y x) ≥ j_Y x. Symmetric: j_Y x ≥ j_Z x. So j_Y = j_Z.
  have hZY : ∀ x, Y.toNucleus x ≤ Z.toNucleus x := fun x => by
    calc Y.toNucleus x ≤ Z.toNucleus (Y.toNucleus x) :=
          NucleusClass.le_apply _ Z.toNucleus
      _ = Z.toNucleus x := (h1 x).symm
  have hYZ : ∀ x, Z.toNucleus x ≤ Y.toNucleus x := fun x => by
    calc Z.toNucleus x ≤ Y.toNucleus (Z.toNucleus x) :=
          NucleusClass.le_apply _ Y.toNucleus
      _ = Y.toNucleus x := (h2 x).symm
  have heq : Y.toNucleus = Z.toNucleus :=
    DFunLike.ext _ _ fun x => le_antisymm (hZY x) (hYZ x)
  -- Recover Y = Z from toNucleus injectivity.
  -- nucleusIsoSublocale is an iso; toNucleus is its inverse.
  have := nucleusIsoSublocale.symm_eq_toNucleus (X := α)
  -- Apply iso injectivity: Sublocale.toNucleus Y = Sublocale.toNucleus Z → Y = Z
  have := nucleusIsoSublocale (X := α)
  exact nucleusIsoSublocale.symm.injective (by
    -- nucleusIsoSublocale.symm has type Sublocale → (Nucleus)ᵒᵈ
    -- toDual (toNucleus Y) = toDual (toNucleus Z) follows from heq.
    change OrderDual.toDual Y.toNucleus = OrderDual.toDual Z.toNucleus
    rw [heq])

/-- Under hypothesis 3 (`IsℂL_eq_ℂκL`), `toSigmaSublocale` is an order
isomorphism `Sublocale α ≃o SigmaSublocale α`. -/
noncomputable def orderIsoOfSurjective (h : IsℂL_eq_ℂκL α) :
    Sublocale α ≃o SigmaSublocale α where
  toFun := toSigmaSublocale
  invFun := Function.invFun toSigmaSublocale
  left_inv := Function.leftInverse_invFun toSigmaSublocale_injective
  right_inv := Function.rightInverse_invFun h
  map_rel_iff' := by
    intro Y Z
    refine ⟨?_, toSigmaSublocale_mono⟩
    -- Reverse direction: toSigmaSublocale Y ≤ toSigmaSublocale Z → Y ≤ Z.
    -- Unfolds to: ∀ a b, j_Z a = j_Z b → j_Y a = j_Y b ⟹ Y ⊆ Z.
    -- Proof: apply hypothesis to (x, j_Z x) — shows j_Y x ≥ j_Z x pointwise.
    -- That means toNucleus Z ≤ toNucleus Y, i.e., Y ≤ Z.
    intro hrel
    have hcmp : ∀ x : α, Z.toNucleus x ≤ Y.toNucleus x := fun x => by
      -- (x, j_Z x) ∈ rel_{j_Z}; transport via hrel: (x, j_Z x) ∈ rel_{j_Y}.
      have : (toSigmaSublocale Z).rel x (Z.toNucleus x) := by
        change Z.toNucleus x = Z.toNucleus (Z.toNucleus x)
        exact (NucleusClass.idempotent x Z.toNucleus).antisymm
          (Z.toNucleus.monotone (NucleusClass.le_apply x Z.toNucleus)) |>.symm
      have hY := hrel x (Z.toNucleus x) this
      change Y.toNucleus x = Y.toNucleus (Z.toNucleus x) at hY
      calc Z.toNucleus x ≤ Y.toNucleus (Z.toNucleus x) :=
            NucleusClass.le_apply _ Y.toNucleus
        _ = Y.toNucleus x := hY.symm
    -- hcmp gives Z.toNucleus ≤ Y.toNucleus pointwise, i.e., Y ≤ Z in Sublocale.
    exact (toNucleus_le_toNucleus (S := Z) (T := Y)).mp (fun x => hcmp x)

/-- **Lemma 4.18, 3 ⇒ 1.** If every σ-frame congruence on `α` is a frame
congruence, then `(Sublocale α)ᵒᵈ` is σ-Lindelöf.

Via the `OrderIso Sublocale α ≃o SigmaSublocale α` (from `orderIsoOfSurjective`),
transport Cor 2.53 (`isLindelof_sigmaSublocale_dual`). -/
theorem isLindelof_sublocale_dual_of_IsℂL_eq_ℂκL (h : IsℂL_eq_ℂκL α) :
    Frame.IsLindelof (Sublocale α)ᵒᵈ := by
  classical
  intro S hcover
  let e := (orderIsoOfSurjective h).dual
  -- Transport the cover across e : (Sublocale α)ᵒᵈ ≃o (SigmaSublocale α)ᵒᵈ.
  have hcover_σ : (⊤ : (SigmaSublocale α)ᵒᵈ) ≤ sSup (e '' S) := by
    rw [← e.map_top, sSup_image, ← e.map_sSup]
    exact e.monotone hcover
  obtain ⟨T_σ, hTsub, hTcnt, hTcov⟩ :=
    SigmaSublocale.isLindelof_sigmaSublocale_dual (e '' S) hcover_σ
  -- Pull T_σ back via e.symm to a countable subset of S.
  refine ⟨e.symm '' T_σ, ?_, hTcnt.image _, ?_⟩
  · -- e.symm '' T_σ ⊆ S: since T_σ ⊆ e '' S, elements are e(Y) for Y ∈ S; e.symm(e Y) = Y.
    rintro _ ⟨Yσ, hYσ, rfl⟩
    obtain ⟨Y, hYS, hYeq⟩ := hTsub hYσ
    rw [← hYeq, e.symm_apply_apply]
    exact hYS
  · -- ⊤ ≤ sSup (e.symm '' T_σ): transport back via e.
    rw [← e.symm.map_top, sSup_image, ← e.symm.map_sSup]
    exact e.symm.monotone hTcov

end Sublocale

/-! ### Lemma 4.18, implication 1 ⇒ 2

`Frame.IsLindelof (Sublocale α)ᵒᵈ` implies `Frame.IsHereditarilyLindelof α`.

**Strategy (Manuell §4.2).** By `isHereditarilyLindelof_iff_forall_isLindelofElem`
it suffices to show every `a : α` is a Lindelöf element. Transport the
hypothesis to `Frame.IsLindelof (Nucleus α)` via the order iso
`(Sublocale α)ᵒᵈ ≃o Nucleus α`. The closed nucleus `Nucleus.closed a` is
complemented (by `Nucleus.open a`), so it is a Lindelöf element. Since
`Nucleus.closed : α → Nucleus α` is an injective sSup-preserving order
embedding, Lindelöf-elementhood pulls back to `a`. -/

namespace Sublocale

/-- `(Sublocale α)ᵒᵈ ≃o Nucleus α`, derived by dualizing `nucleusIsoSublocale`. -/
def orderIsoNucleus : (Sublocale α)ᵒᵈ ≃o Nucleus α :=
  (nucleusIsoSublocale (X := α)).symm.dual

@[simp] theorem orderIsoNucleus_apply (Y : (Sublocale α)ᵒᵈ) :
    orderIsoNucleus Y = (OrderDual.ofDual Y).toNucleus := rfl

/-- **Lemma 4.18, 1 ⇒ 2.** If `(Sublocale α)ᵒᵈ` is σ-Lindelöf, then `α` is
hereditarily Lindelöf. -/
theorem isHereditarilyLindelof_of_isLindelof_sublocale_dual
    (h : Frame.IsLindelof (Sublocale α)ᵒᵈ) : Frame.IsHereditarilyLindelof α := by
  -- Transport to `Nucleus α`.
  have hNuc : Frame.IsLindelof (Nucleus α) :=
    h.orderIso orderIsoNucleus
  rw [isHereditarilyLindelof_iff_forall_isLindelofElem]
  intro a
  -- `closed a` is complemented in `Nucleus α`, hence a Lindelöf element.
  have hLelem : Frame.IsLindelofElem (Nucleus.closed a) :=
    Frame.IsLindelofElem.of_isCompl_of_isLindelof
      (Nucleus.isCompl_closed_open a) hNuc
  -- Pull back via injective sSup-preserving `closed : α → Nucleus α`.
  intro S hS
  have hcover : Nucleus.closed a ≤ sSup (Nucleus.closed '' S) := by
    rw [Nucleus.closed_sSup]; exact Nucleus.closed_mono hS
  obtain ⟨T, hTsub, hTcnt, hTcov⟩ := hLelem _ hcover
  let T₀ : Set α := S ∩ Nucleus.closed ⁻¹' T
  have hT₀_img : Nucleus.closed '' T₀ = T := by
    ext n
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ⟨_, haT⟩, rfl⟩; exact haT
    · intro hnT
      obtain ⟨b, hbS, rfl⟩ := hTsub hnT
      exact ⟨b, ⟨hbS, hnT⟩, rfl⟩
  refine ⟨T₀, Set.inter_subset_left, ?_, ?_⟩
  · exact (hTcnt.preimage Nucleus.closed_injective).mono Set.inter_subset_right
  · -- a ≤ sSup T₀: from closed a ≤ sSup (closed '' T₀) = closed (sSup T₀).
    have : Nucleus.closed a ≤ Nucleus.closed (sSup T₀) := by
      rw [← Nucleus.closed_sSup, hT₀_img]
      exact hTcov
    exact Nucleus.closed_le_closed_iff.mp this

end Sublocale
