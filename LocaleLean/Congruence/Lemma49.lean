/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Congruence.Lemma257
import LocaleLean.Congruence.Spatial
import LocaleLean.Point

/-!
# Manuell Lemma 4.9 — primes of the congruence frame

**Claim**: `C : SigmaSublocale α` is a prime element of the frame
`(SigmaSublocale α)ᵒᵈ` iff `C = clearCongr P` for some prime σ-ideal `P`.

We split the statement into two parts and prove the backward direction
(`IsPrime P → IsManuellPrime (clearCongr P)`) in full. The forward direction
requires the standard "prime element ↔ frame hom to 2" correspondence for
frames, which is substantial general frame theory left for a follow-up.

## Strategy (backward direction)

1. Define `IsManuellPrime C : Prop` as "`C ≠ ⊥` and `C ≤ A ⊔ B → C ≤ A ∨ C ≤ B`".
2. Show `SigmaIdeal.IsPrime J ↔ IsManuellPrime (idealToCong J)` (transport of
   primality via the antitone `maddenOrderIso`).
3. Show `SigmaIdeal.IsPrime (congToIdeal (clearCongr P))` when `P` is prime.
4. Combine with `idealToCong (congToIdeal (clearCongr P)) = clearCongr P` to
   conclude.

## References

* Manuell, *Congruence frames of frames and κ-frames*, Lemma 4.9.
-/

universe u v

open SigmaSublocale SigmaIdeal

namespace SigmaSublocale

variable {α : Type u} [SigmaFrame α]

/-- A σ-sublocale `C` is **Manuell-prime** if it is a prime element of the
congruence frame `(SigmaSublocale α)ᵒᵈ`. Unfolded: `C ≠ ⊥` (our order;
Manuell's `⊤` is our `⊥`) and whenever `C ≤ A ⊔ B`, either `C ≤ A` or `C ≤ B`.

Manuell writes this as `p ≠ 1 and a ∧ b ≤ p → a ≤ p ∨ b ≤ p`; translation
through the dualized order yields our formulation. -/
structure IsManuellPrime (C : SigmaSublocale α) : Prop where
  ne_bot : C ≠ ⊥
  le_sup_imp : ∀ A B : SigmaSublocale α, C ≤ A ⊔ B → C ≤ A ∨ C ≤ B

/-- For any point `f : α →σ Prop`, the σ-sublocale kernel of `f` equals the
clear congruence of its σ-ideal kernel (which is prime by
`Point.kernel_isPrime`). This is a sublocale-level analogue of
`Point.pointOfPrime_kernel`. -/
theorem kernel_eq_clearCongr_pointKernel (f : α →σ Prop) :
    SigmaSublocale.kernel f = clearCongr (Point.kernel f) := by
  classical
  apply SigmaSublocale.ext
  intro x y
  rw [clearCongr_rel_of_prime (Point.kernel_isPrime f)]
  change (f x = f y) ↔ (x ∈ Point.kernel f ↔ y ∈ Point.kernel f)
  simp only [Point.mem_kernel]
  refine ⟨fun heq => by rw [heq], fun hiff => ?_⟩
  apply propext
  refine ⟨fun hfx => ?_, fun hfy => ?_⟩
  · by_contra hfy_neg; exact (hiff.mpr hfy_neg) hfx
  · by_contra hfx_neg; exact (hiff.mp hfx_neg) hfy

end SigmaSublocale

namespace CongruenceFrame

variable {α : Type u} [SigmaFrame α] [DecidableEq α]

/-! ### Transport primality across `maddenOrderIso` -/

/-- `congToIdeal ⊤ = ⊥`: the top σ-sublocale (= total = only reflexive pairs)
has only `{Δ_a ⊓ ∇_a | a : α} = {⊥}` as generators, so generates the trivial
σ-ideal. -/
theorem congToIdeal_top : congToIdeal (⊤ : SigmaSublocale α) = ⊥ := by
  refine le_antisymm ?_ bot_le
  refine SigmaIdeal.generated_le ?_
  rintro _ ⟨a, b, hab, rfl⟩
  -- hab : (⊤ : SigmaSublocale α).rel a b, i.e., a = b.
  change a = b at hab
  subst hab
  -- Δ_a ⊓ ∇_a = ⊥ (complement).
  rw [SigmaIdeal.mem_bot]
  rw [show delta a ⊓ nabla a = nabla a ⊓ delta a from inf_comm _ _, nabla_inf_delta]

/-- `idealToCong ⊤ = ⊥`: the top σ-ideal (which contains `⊤ : 𝔠L`) identifies
all pairs via the witness `j = ⊤`. -/
theorem idealToCong_top : idealToCong (⊤ : SigmaIdeal (CongruenceFrame α)) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro a b _
  exact ⟨⊤, SigmaIdeal.mem_top _, by rw [sup_top_eq, sup_top_eq]⟩

/-- `congToIdeal` takes joins to meets (antitone bijection via Madden). -/
theorem congToIdeal_sup (A B : SigmaSublocale α) :
    congToIdeal (A ⊔ B) = congToIdeal A ⊓ congToIdeal B := by
  apply le_antisymm
  · -- cT (A ⊔ B) ≤ cT A ⊓ cT B via antitone on the two coords.
    exact le_inf (congToIdeal_antitone (le_sup_left : A ≤ A ⊔ B))
      (congToIdeal_antitone (le_sup_right : B ≤ A ⊔ B))
  · -- Reverse: (cT A ⊓ cT B) ≤ cT (A ⊔ B) via double antitone + Madden inversion.
    have hA : congToIdeal A ⊓ congToIdeal B ≤ congToIdeal A := inf_le_left
    have hB : congToIdeal A ⊓ congToIdeal B ≤ congToIdeal B := inf_le_right
    have hAA : A ≤ idealToCong (congToIdeal A ⊓ congToIdeal B) := by
      have := idealToCong_antitone hA
      rwa [idealToCong_congToIdeal] at this
    have hBB : B ≤ idealToCong (congToIdeal A ⊓ congToIdeal B) := by
      have := idealToCong_antitone hB
      rwa [idealToCong_congToIdeal] at this
    have hAB : A ⊔ B ≤ idealToCong (congToIdeal A ⊓ congToIdeal B) := sup_le hAA hBB
    have := congToIdeal_antitone hAB
    rwa [congToIdeal_idealToCong] at this

private theorem idealToCong_injective :
    Function.Injective (idealToCong (α := α)) := by
  intro J₁ J₂ hEq
  calc J₁ = congToIdeal (idealToCong J₁) := (congToIdeal_idealToCong J₁).symm
    _ = congToIdeal (idealToCong J₂) := by rw [hEq]
    _ = J₂ := congToIdeal_idealToCong J₂

private theorem congToIdeal_injective :
    Function.Injective (congToIdeal (α := α)) := by
  intro Y₁ Y₂ hEq
  calc Y₁ = idealToCong (congToIdeal Y₁) := (idealToCong_congToIdeal Y₁).symm
    _ = idealToCong (congToIdeal Y₂) := by rw [hEq]
    _ = Y₂ := idealToCong_congToIdeal Y₂

/-- **Primality transport.** `J : SigmaIdeal (CongruenceFrame α)` is prime iff
`idealToCong J` is Manuell-prime. -/
theorem isPrime_iff_isManuellPrime_idealToCong
    (J : SigmaIdeal (CongruenceFrame α)) :
    SigmaIdeal.IsPrime J ↔ IsManuellPrime (idealToCong J) := by
  refine ⟨fun hJ => ?_, fun hC => ?_⟩
  · refine ⟨?_, ?_⟩
    · -- idealToCong J ≠ ⊥ iff J ≠ ⊤ (using idealToCong_top).
      intro h
      apply hJ.proper
      have : idealToCong J = idealToCong ⊤ := by rw [h, idealToCong_top]
      have := idealToCong_injective this
      exact this ▸ SigmaIdeal.mem_top _
    · intro A B hAB
      -- hAB : idealToCong J ≤ A ⊔ B.
      -- Via antitone congToIdeal: congToIdeal (A ⊔ B) ≤ congToIdeal (idealToCong J) = J.
      have hinv : congToIdeal (idealToCong J) = J := congToIdeal_idealToCong J
      have h1 : congToIdeal (A ⊔ B) ≤ J := by rw [← hinv]; exact congToIdeal_antitone hAB
      rw [congToIdeal_sup] at h1
      rcases hJ.inf_le_imp h1 with hA | hB
      · left
        have := idealToCong_antitone hA
        rwa [idealToCong_congToIdeal] at this
      · right
        have := idealToCong_antitone hB
        rwa [idealToCong_congToIdeal] at this
  · refine ⟨?_, ?_⟩
    · -- J proper: ⊤ ∉ J.
      intro h
      apply hC.ne_bot
      have hJtop : J = ⊤ := by
        apply SetLike.ext
        intro j
        exact ⟨fun _ => SigmaIdeal.mem_top _, fun _ => J.down_closed' le_top h⟩
      calc idealToCong J = idealToCong ⊤ := by rw [hJtop]
        _ = ⊥ := idealToCong_top
    · intro x y hxy
      -- x ⊓ y ∈ J → x ∈ J ∨ y ∈ J.
      -- Use lattice form: principal (x ⊓ y) ≤ J → principal x ≤ J ∨ principal y ≤ J.
      by_contra hcon
      push_neg at hcon
      obtain ⟨hxJ, hyJ⟩ := hcon
      -- So principal x ⊓ principal y ≤ J but neither principal x ≤ J nor principal y ≤ J.
      have hxyJ : SigmaIdeal.principal x ⊓ SigmaIdeal.principal y ≤ J := by
        rw [← SigmaIdeal.principal_inf]
        exact SigmaIdeal.principal_le_iff.mpr hxy
      have hnxJ : ¬ SigmaIdeal.principal x ≤ J := fun h => hxJ (h (SigmaIdeal.self_mem_principal x))
      have hnyJ : ¬ SigmaIdeal.principal y ≤ J := fun h => hyJ (h (SigmaIdeal.self_mem_principal y))
      -- Apply IsManuellPrime at A = idealToCong (principal x), B = idealToCong (principal y).
      set A := idealToCong (SigmaIdeal.principal x)
      set B := idealToCong (SigmaIdeal.principal y)
      -- idealToCong J ≤ A ⊔ B by transport of `hxyJ`.
      have hle : idealToCong J ≤ A ⊔ B := by
        have h1 : idealToCong J ≤ idealToCong (SigmaIdeal.principal x ⊓ SigmaIdeal.principal y) :=
          idealToCong_antitone hxyJ
        -- Need idealToCong (X ⊓ Y) = idealToCong X ⊔ idealToCong Y.
        have heq : idealToCong (SigmaIdeal.principal x ⊓ SigmaIdeal.principal y) = A ⊔ B := by
          apply congToIdeal_injective
          rw [congToIdeal_sup, congToIdeal_idealToCong, congToIdeal_idealToCong,
              congToIdeal_idealToCong]
        rw [heq] at h1
        exact h1
      rcases hC.le_sup_imp A B hle with hA | hB
      · apply hnxJ
        have := congToIdeal_antitone hA
        rwa [congToIdeal_idealToCong, congToIdeal_idealToCong] at this
      · apply hnyJ
        have := congToIdeal_antitone hB
        rwa [congToIdeal_idealToCong, congToIdeal_idealToCong] at this

/-- **Primality transport (via `congToIdeal`).** `C : SigmaSublocale α` is
Manuell-prime iff `congToIdeal C` is a prime σ-ideal. -/
theorem isManuellPrime_iff_isPrime_congToIdeal (C : SigmaSublocale α) :
    IsManuellPrime C ↔ SigmaIdeal.IsPrime (congToIdeal C) := by
  rw [isPrime_iff_isManuellPrime_idealToCong, idealToCong_congToIdeal]

/-! ### Backward direction of Lemma 4.9 via Prop-valued σ-frame homs

Given a prime σ-ideal `P : SigmaIdeal α`, the point `pointOfPrime P : α →σ Prop`
lifts (using the universal property of `CongruenceFrame`, since `Prop` is
Boolean and admits pointwise complementation) to a σ-frame hom
`ϕ : CongruenceFrame α →σ Prop`. We show `kernel (ϕ ∘ nablaHom) = clearCongr P`
and use Lemma 2.57 + primality of the Prop-kernel to conclude. -/

section Backward

variable {α : Type u} [SigmaFrame α] [DecidableEq α]

/-- The σ-frame hom `𝔠L →σ Prop` induced by a prime σ-ideal `P`: sends `∇_a` to
`a ∉ P`, `Δ_a` to `a ∈ P` (Boolean complements in `Prop`). -/
noncomputable def clearHom {P : SigmaIdeal α} (hP : P.IsPrime) :
    CongruenceFrame α →σ Prop :=
  lift (pointOfPrime P hP) (fun a => a ∈ P)
    (fun a => by
      change (a ∉ P) ⊓ (a ∈ P) = ⊥
      change (a ∉ P ∧ a ∈ P) = False
      exact propext ⟨fun ⟨h1, h2⟩ => h1 h2, False.elim⟩)
    (fun a => by
      change (a ∉ P) ⊔ (a ∈ P) = ⊤
      change (a ∉ P ∨ a ∈ P) = True
      classical
      exact propext ⟨fun _ => trivial, fun _ => (em (a ∈ P)).symm⟩)

@[simp] theorem clearHom_nabla {P : SigmaIdeal α} (hP : P.IsPrime) (a : α) :
    clearHom hP (nabla a) = (a ∉ P) :=
  lift_nabla _ _ _ _ a

@[simp] theorem clearHom_delta {P : SigmaIdeal α} (hP : P.IsPrime) (a : α) :
    clearHom hP (delta a) = (a ∈ P) :=
  lift_delta _ _ _ _ a

/-- `clearHom` pre-composed with `nablaHom` applied at `a` gives `a ∉ P`. -/
theorem clearHom_nabla_apply {P : SigmaIdeal α} (hP : P.IsPrime) (a : α) :
    (clearHom hP).comp nablaHom a ↔ a ∉ P := by
  change (clearHom hP) (nabla a) ↔ a ∉ P
  rw [clearHom_nabla]

/-- The kernel of `clearHom ∘ nablaHom` (as a σ-sublocale of α) is
`clearCongr P`. -/
theorem kernel_clearHom_comp_nablaHom {P : SigmaIdeal α} (hP : P.IsPrime) :
    kernel ((clearHom hP).comp nablaHom) = clearCongr P := by
  apply SigmaSublocale.ext
  intro x y
  change ((clearHom hP).comp nablaHom x = (clearHom hP).comp nablaHom y) ↔
    (clearCongr P).rel x y
  rw [clearCongr_rel_of_prime hP]
  -- Reduce: (x ∉ P ↔ y ∉ P) ↔ (x ∈ P ↔ y ∈ P), using propext.
  have hx : (clearHom hP).comp nablaHom x ↔ x ∉ P := clearHom_nabla_apply hP x
  have hy : (clearHom hP).comp nablaHom y ↔ y ∉ P := clearHom_nabla_apply hP y
  classical
  refine ⟨fun heq => ?_, fun hiff => ?_⟩
  · -- heq : prop equality of the two applications
    have : (x ∉ P) ↔ (y ∉ P) := hx.symm.trans (heq ▸ hy)
    tauto
  · apply propext
    rw [hx, hy]
    tauto

/-- **Lemma 2.57 applied at `clearHom hP`.** The σ-ideal `congToIdeal (clearCongr P)`
equals `generalizedClosedStar (kernel (clearHom hP))`. -/
theorem congToIdeal_clearCongr_eq_generalizedClosedStar {P : SigmaIdeal α}
    (hP : P.IsPrime) :
    congToIdeal (clearCongr P) =
      generalizedClosedStar (kernel (clearHom hP)) := by
  rw [← kernel_clearHom_comp_nablaHom hP]
  exact (generalizedClosedStar_kernel_eq_congToIdeal (clearHom hP)).symm

/-! ### Key characterization: `j ∈ gCS(kernel ϕ) ⟺ ϕ j = ⊥`

For ANY σ-frame hom `ϕ : α →σ M`, the σ-ideal `generalizedClosedStar (kernel ϕ)`
consists exactly of those `j : α` with `ϕ j = ⊥`. Forward: specialize the
sup-congruence condition at `(x, y) = (⊥, j)`. Reverse: apply `ϕ` to
`x ⊔ j = y ⊔ j`, using `ϕ(x ⊔ j) = ϕ x ⊔ ϕ j` (binary sup preservation). -/

theorem mem_generalizedClosedStar_kernel_iff
    {β γ : Type*} [SigmaFrame β] [SigmaFrame γ]
    (ϕ : β →σ γ) {j : β} :
    j ∈ generalizedClosedStar (kernel ϕ) ↔ ϕ j = ⊥ := by
  rw [← SigmaIdeal.principal_le_iff, generalizedClosedStar_galois,
      generalizedClosed_principal]
  refine ⟨fun h => ?_, fun h x y hxy => ?_⟩
  · -- kernel ϕ ≤ closedSub j. Specialize at x = ⊥, y = j.
    have heq : (⊥ : β) ⊔ j = j ⊔ j := by rw [bot_sup_eq, sup_idem]
    have hkey : ϕ ⊥ = ϕ j := h ⊥ j heq
    rw [SigmaFrameHom.map_bot] at hkey
    exact hkey.symm
  · -- ϕ j = ⊥. Apply ϕ to x ⊔ j = y ⊔ j.
    have hap := congrArg ϕ hxy
    rw [SigmaFrameHom.map_sup, SigmaFrameHom.map_sup, h, sup_bot_eq, sup_bot_eq] at hap
    exact hap

/-! ### Primality of `gCS(kernel ϕ)` for `ϕ : 𝔠L →σ Prop`

In `Prop`, `P ⊓ Q = ⊥ ⟺ P = ⊥ ∨ Q = ⊥`. Combined with ϕ preserving ⊓,
this gives primality of the kernel ideal. -/

/-- **Primality**: `generalizedClosedStar (kernel ϕ)` is a prime σ-ideal when
`ϕ : α →σ Prop`. -/
theorem generalizedClosedStar_kernel_isPrime_of_prop
    {β : Type*} [SigmaFrame β] (ϕ : β →σ Prop) (hproper : ϕ ⊤ ≠ ⊥) :
    (generalizedClosedStar (kernel ϕ)).IsPrime := by
  refine ⟨?_, ?_⟩
  · -- IsProper: ⊤ ∉ gCS(kernel ϕ).
    intro h
    rw [mem_generalizedClosedStar_kernel_iff] at h
    exact hproper h
  · -- Prime: j ⊓ k ∈ gCS → j ∈ gCS ∨ k ∈ gCS.
    intro j k hjk
    rw [mem_generalizedClosedStar_kernel_iff] at hjk ⊢
    rw [SigmaFrameHom.map_inf] at hjk
    -- hjk : ϕ j ⊓ ϕ k = ⊥ in Prop. In Prop, ⊓ = ∧, ⊥ = False.
    -- So ϕ j ∧ ϕ k = False, i.e., ¬(ϕ j ∧ ϕ k).
    -- Equivalently (classically): ¬ ϕ j ∨ ¬ ϕ k, i.e., ϕ j = ⊥ ∨ ϕ k = ⊥.
    rw [mem_generalizedClosedStar_kernel_iff]
    classical
    by_contra hcon
    push_neg at hcon
    obtain ⟨hj, hk⟩ := hcon
    -- hj : ϕ j ≠ ⊥, so (classically) ϕ j = ⊤, meaning ϕ j holds.
    -- Similarly ϕ k.
    have hϕj : ϕ j := by
      by_contra h
      exact hj (propext ⟨fun hϕj => h hϕj, False.elim⟩)
    have hϕk : ϕ k := by
      by_contra h
      exact hk (propext ⟨fun hϕk => h hϕk, False.elim⟩)
    -- But hjk : ϕ j ⊓ ϕ k = ⊥. So ϕ j ∧ ϕ k = False. Contradiction.
    have : (ϕ j ⊓ ϕ k : Prop) := ⟨hϕj, hϕk⟩
    rw [hjk] at this
    exact this

/-- **Manuell Lemma 4.9 (backward direction).** If `P` is a prime σ-ideal of
`α`, then `clearCongr P : SigmaSublocale α` is Manuell-prime (a prime element
of the congruence frame `(SigmaSublocale α)ᵒᵈ`). -/
theorem isManuellPrime_clearCongr {P : SigmaIdeal α} (hP : P.IsPrime) :
    IsManuellPrime (clearCongr P) := by
  rw [isManuellPrime_iff_isPrime_congToIdeal,
      congToIdeal_clearCongr_eq_generalizedClosedStar hP]
  refine generalizedClosedStar_kernel_isPrime_of_prop (clearHom hP) ?_
  -- clearHom hP ⊤ = ⊤ ≠ ⊥.
  rw [SigmaFrameHom.map_top]
  -- (⊤ : Prop) ≠ ⊥ = False ≠ True? ⊤ = True in Prop.
  simp

/-! ### Forward direction of Lemma 4.9

Given a Manuell-prime `C`, Madden gives a prime σ-ideal `J = congToIdeal C`
of `𝔠L`. Its associated point `ψ = pointOfPrime J : 𝔠L →σ Prop` composes with
`nablaHom` to give a point `f := ψ ∘ ∇_• : α →σ Prop`. The σ-ideal
`Point.kernel f` is prime, and we show `C = clearCongr (Point.kernel f)`:

1. By `kernel_eq_clearCongr_pointKernel`, `clearCongr (Point.kernel f) =
   SigmaSublocale.kernel f`.
2. By Madden injectivity, it suffices to show `congToIdeal (kernel f) =
   congToIdeal C`.
3. By Lemma 2.57, `congToIdeal (kernel (ψ ∘ ∇_•)) =
   generalizedClosedStar (kernel ψ)`.
4. By `mem_generalizedClosedStar_kernel_iff`, `j ∈ generalizedClosedStar
   (kernel ψ) ↔ ψ j = ⊥ ↔ j ∈ J = congToIdeal C` (using classical DNE on
   the Boolean target `Prop`).
-/

/-- **Manuell Lemma 4.9 (forward direction).** Every Manuell-prime σ-sublocale
of `α` is the clear congruence of some prime σ-ideal of `α`. -/
theorem clearCongr_of_isManuellPrime {C : SigmaSublocale α}
    (hC : IsManuellPrime C) :
    ∃ P : SigmaIdeal α, P.IsPrime ∧ C = clearCongr P := by
  classical
  have hJ : (congToIdeal C).IsPrime :=
    (isManuellPrime_iff_isPrime_congToIdeal C).mp hC
  refine ⟨Point.kernel ((pointOfPrime (congToIdeal C) hJ).comp nablaHom),
          Point.kernel_isPrime _, ?_⟩
  rw [← kernel_eq_clearCongr_pointKernel]
  -- Goal: C = SigmaSublocale.kernel ((pointOfPrime (congToIdeal C) hJ).comp nablaHom).
  symm
  apply congToIdeal_injective
  rw [← generalizedClosedStar_kernel_eq_congToIdeal
        (pointOfPrime (congToIdeal C) hJ)]
  -- Goal: generalizedClosedStar (kernel (pointOfPrime (congToIdeal C) hJ)) = congToIdeal C.
  apply SetLike.ext
  intro j
  rw [mem_generalizedClosedStar_kernel_iff]
  -- Goal: pointOfPrime (congToIdeal C) hJ j = ⊥ ↔ j ∈ congToIdeal C.
  change ((j ∉ congToIdeal C) = False) ↔ j ∈ congToIdeal C
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hjJ
    exact (h ▸ hjJ : False)
  · exact propext ⟨fun hjJ => hjJ h, False.elim⟩

/-- **Manuell Lemma 4.9.** A σ-sublocale `C` of `α` is Manuell-prime (a prime
element of the congruence frame `(SigmaSublocale α)ᵒᵈ`) iff `C = clearCongr P`
for some prime σ-ideal `P` of `α`. -/
theorem isManuellPrime_iff_clearCongr {C : SigmaSublocale α} :
    IsManuellPrime C ↔ ∃ P : SigmaIdeal α, P.IsPrime ∧ C = clearCongr P :=
  ⟨clearCongr_of_isManuellPrime,
   fun ⟨_, hP, hCP⟩ => hCP ▸ isManuellPrime_clearCongr hP⟩

/-! ### Bijection form of Lemma 4.9 -/

/-- `clearCongr` is injective on prime σ-ideals: distinct primes give distinct
clear congruences. (Test on the pair `(a, ⊥)` and use `⊥ ∈ P` to extract
membership equivalence.) -/
theorem clearCongr_injective_on_prime
    {P P' : SigmaIdeal α} (hP : P.IsPrime) (hP' : P'.IsPrime)
    (h : clearCongr P = clearCongr P') : P = P' := by
  apply SetLike.ext
  intro a
  have hpr : (clearCongr P).rel a ⊥ ↔ (clearCongr P').rel a ⊥ := by rw [h]
  rw [SigmaSublocale.clearCongr_rel_of_prime hP,
      SigmaSublocale.clearCongr_rel_of_prime hP'] at hpr
  -- hpr : (a ∈ P ↔ ⊥ ∈ P) ↔ (a ∈ P' ↔ ⊥ ∈ P').
  -- ⊥ ∈ P, ⊥ ∈ P' (always), so the inner iffs collapse.
  have hb : (⊥ : α) ∈ P := P.bot_mem
  have hb' : (⊥ : α) ∈ P' := P'.bot_mem
  tauto

/-- **Manuell Lemma 4.9 — bijection form.** Manuell-primes of `SigmaSublocale α`
correspond bijectively to prime σ-ideals of `α` via `P ↦ clearCongr P`. -/
noncomputable def manuellPrimeEquiv :
    {P : SigmaIdeal α // P.IsPrime} ≃
      {C : SigmaSublocale α // IsManuellPrime C} :=
  Equiv.ofBijective
    (fun P => ⟨clearCongr P.1, isManuellPrime_clearCongr P.2⟩)
    ⟨fun P P' h =>
        Subtype.ext (clearCongr_injective_on_prime P.2 P'.2
          (congrArg Subtype.val h)),
     fun ⟨C, hC⟩ => by
       obtain ⟨P, hP, hCP⟩ := clearCongr_of_isManuellPrime hC
       exact ⟨⟨P, hP⟩, Subtype.ext hCP.symm⟩⟩

end Backward

/-! ### Status of the full Lemma 4.9

**Both directions landed** as `isManuellPrime_iff_clearCongr` (with
`isManuellPrime_clearCongr` and `clearCongr_of_isManuellPrime` as the two
halves). The forward direction routes through the chain
`Manuell-prime C ⟶ prime σ-ideal of 𝔠L (Madden) ⟶ point of 𝔠L
⟶ point of α (precompose with ∇_•) ⟶ prime σ-ideal of α (Point.kernel)`
and uses Lemma 2.57 to identify the resulting σ-sublocale kernel with `C`. -/

end CongruenceFrame
