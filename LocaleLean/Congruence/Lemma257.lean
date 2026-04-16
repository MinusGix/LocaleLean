/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Congruence.Madden
import LocaleLean.Congruence.Tower
import LocaleLean.Congruence.Closure

/-!
# Manuell Lemma 2.57 — kernel of a map out of `𝔠L`

For any σ-frame homomorphism `ϕ : CongruenceFrame α →σ M`,

  `cℓ(ker ϕ) = ∇̃_{ker(ϕ ∘ ∇_•)}`

where `cℓ = genClosure`, `∇̃_I = generalizedClosed I`, and
`ker(ϕ ∘ ∇_•) : SigmaSublocale α` has `Δ_a ⊓ ∇_b`-generated σ-ideal
`congToIdeal (ker (ϕ ∘ ∇_•)) : SigmaIdeal (CongruenceFrame α)`.

## Strategy

By `generalizedClosed_injective`, the claim reduces to the σ-ideal identity

  `generalizedClosedStar (kernel ϕ) = congToIdeal (kernel (ϕ ∘ nablaHom))`

in `SigmaIdeal (CongruenceFrame α)`. Both σ-ideals are determined by which
`∇_a ⊓ Δ_b` they contain (via the normal form `exists_normalForm` plus
σSup-closedness). We show membership is equivalent for such elements:

* **A-direction** (`J₂ ≤ J₁`): If `ϕ(∇_c) = ϕ(∇_d)`, then
  `ϕ(Δ_c ⊓ ∇_d) = ϕ(Δ_c) ⊓ ϕ(∇_d) = ¬ϕ(∇_c) ⊓ ϕ(∇_c) = ⊥` (complementarity
  of `ϕ(∇_a)` and `ϕ(Δ_a)` in `M`). Then the condition `x ⊔ j = y ⊔ j →
  ϕ(x) = ϕ(y)` follows by applying `ϕ`.

* **B-direction** (`J₁ ≤ J₂`): Given `∇_a ⊓ Δ_b ∈ J₁`, apply the condition
  at `(x, y) = (⊥, ∇_a ⊓ Δ_b)` (where `x ⊔ j = y ⊔ j = j`) to get
  `ϕ(∇_a ⊓ Δ_b) = ⊥`. Via complementarity this gives `ϕ(∇_a) ≤ ϕ(∇_b)`,
  so `ϕ(∇_{a⊔b}) = ϕ(∇_b)`, i.e., `(b, a⊔b) ∈ kernel (ϕ ∘ ∇)`. The witness
  `Δ_b ⊓ ∇_{a⊔b}` (a generator of `J₂`) dominates `∇_a ⊓ Δ_b`, so by
  down-closure `∇_a ⊓ Δ_b ∈ J₂`.

## References

* Manuell, *Congruence frames of frames and κ-frames*, Lemma 2.57.
-/

universe u v

open SigmaSublocale SigmaIdeal

namespace CongruenceFrame

variable {α : Type u} [SigmaFrame α] [DecidableEq α]
variable {M : Type v} [SigmaFrame M]

/-! ### Helper: characterization of membership in `generalizedClosedStar (kernel ϕ)` -/

/-- `j ∈ generalizedClosedStar (kernel ϕ)` iff `ϕ collapses everything that `j`
already identifies (in the sense of `closedSub j`). -/
theorem mem_generalizedClosedStar_kernel (ϕ : CongruenceFrame α →σ M)
    {j : CongruenceFrame α} :
    j ∈ generalizedClosedStar (kernel ϕ) ↔
      ∀ x y : CongruenceFrame α, x ⊔ j = y ⊔ j → ϕ x = ϕ y := by
  rw [← SigmaIdeal.principal_le_iff,
      generalizedClosedStar_galois,
      generalizedClosed_principal]
  refine ⟨fun h x y hxy => h x y hxy, fun h x y hxy => h x y hxy⟩

/-! ### A-direction: every generator of `J₂` is in `J₁` -/

/-- For any `ϕ : 𝔠L →σ M` and `a : α`, `ϕ(∇_a) ⊓ ϕ(Δ_a) = ⊥` (the two are
complements). -/
private theorem map_nabla_inf_map_delta (ϕ : CongruenceFrame α →σ M) (a : α) :
    ϕ (nabla a) ⊓ ϕ (delta a) = ⊥ :=
  (isCompl_map_nabla_map_delta ϕ a).inf_eq_bot

/-- If `ϕ(∇_c) = ϕ(∇_d)`, then `ϕ(Δ_c ⊓ ∇_d) = ⊥`. -/
private theorem map_delta_inf_nabla_eq_bot (ϕ : CongruenceFrame α →σ M)
    {c d : α} (h : ϕ (nabla c) = ϕ (nabla d)) :
    ϕ (delta c ⊓ nabla d) = ⊥ := by
  rw [SigmaFrameHom.map_inf, ← h, inf_comm]
  exact map_nabla_inf_map_delta ϕ c

/-- **Claim A.** If `ϕ(∇_c) = ϕ(∇_d)`, then `Δ_c ⊓ ∇_d ∈ generalizedClosedStar (kernel ϕ)`. -/
theorem delta_inf_nabla_mem_generalizedClosedStar_kernel
    (ϕ : CongruenceFrame α →σ M) {c d : α} (h : ϕ (nabla c) = ϕ (nabla d)) :
    delta c ⊓ nabla d ∈ generalizedClosedStar (kernel ϕ) := by
  rw [mem_generalizedClosedStar_kernel]
  intro x y hxy
  have hj : ϕ (delta c ⊓ nabla d) = ⊥ := map_delta_inf_nabla_eq_bot ϕ h
  -- Apply ϕ to the hypothesis and use ϕ(j) = ⊥.
  have h1 : ϕ (x ⊔ (delta c ⊓ nabla d)) = ϕ x := by
    rw [SigmaFrameHom.map_sup, hj, sup_bot_eq]
  have h2 : ϕ (y ⊔ (delta c ⊓ nabla d)) = ϕ y := by
    rw [SigmaFrameHom.map_sup, hj, sup_bot_eq]
  rw [← h1, ← h2, hxy]

/-- **A-direction.** `congToIdeal (kernel (ϕ ∘ nablaHom)) ≤ generalizedClosedStar (kernel ϕ)`. -/
theorem congToIdeal_kernel_le_generalizedClosedStar_kernel
    (ϕ : CongruenceFrame α →σ M) :
    congToIdeal (kernel (ϕ.comp nablaHom)) ≤
      generalizedClosedStar (kernel ϕ) := by
  refine SigmaIdeal.generated_le ?_
  rintro _ ⟨c, d, hcd, rfl⟩
  -- hcd : (kernel (ϕ.comp nablaHom)).rel c d, i.e., ϕ(∇_c) = ϕ(∇_d).
  have hϕ : ϕ (nabla c) = ϕ (nabla d) := hcd
  exact delta_inf_nabla_mem_generalizedClosedStar_kernel ϕ hϕ

/-! ### B-direction: from `J₁`-membership of `∇_a ⊓ Δ_b`, derive `J₂`-membership -/

/-- If `∇_a ⊓ Δ_b ∈ generalizedClosedStar (kernel ϕ)`, then `ϕ(∇_a ⊓ Δ_b) = ⊥`.
Apply the characterization at `(x, y) = (⊥, ∇_a ⊓ Δ_b)`: both sides `x ⊔ j =
y ⊔ j = j`, so `ϕ(⊥) = ϕ(j)`. -/
private theorem map_of_mem_generalizedClosedStar_kernel
    (ϕ : CongruenceFrame α →σ M) {j : CongruenceFrame α}
    (hj : j ∈ generalizedClosedStar (kernel ϕ)) :
    ϕ j = ⊥ := by
  rw [mem_generalizedClosedStar_kernel] at hj
  -- Apply at (x, y) = (⊥, j): x ⊔ j = j = y ⊔ j, so ϕ(⊥) = ϕ(j).
  have heq : (⊥ : CongruenceFrame α) ⊔ j = j ⊔ j := by rw [bot_sup_eq, sup_idem]
  have h := hj ⊥ j heq
  rw [SigmaFrameHom.map_bot] at h
  exact h.symm

/-- From `ϕ(∇_a ⊓ Δ_b) = ⊥`, derive `ϕ(∇_a) ≤ ϕ(∇_b)`. Uses complementarity
of `ϕ(∇_b)` and `ϕ(Δ_b)` in `M`. -/
private theorem map_nabla_le_of_map_nabla_inf_delta_eq_bot
    (ϕ : CongruenceFrame α →σ M) {a b : α}
    (h : ϕ (nabla a ⊓ delta b) = ⊥) :
    ϕ (nabla a) ≤ ϕ (nabla b) := by
  rw [SigmaFrameHom.map_inf] at h
  -- ϕ(∇_a) ⊓ ϕ(Δ_b) = ⊥. Using IsCompl (ϕ(∇_b), ϕ(Δ_b)), infer ϕ(∇_a) ≤ ϕ(∇_b).
  have hcompl : IsCompl (ϕ (nabla b)) (ϕ (delta b)) :=
    isCompl_map_nabla_map_delta ϕ b
  -- `x ⊓ y' = ⊥ ⟹ x ≤ y` where y' is complement of y.
  calc ϕ (nabla a)
      = ϕ (nabla a) ⊓ ⊤ := (inf_top_eq _).symm
    _ = ϕ (nabla a) ⊓ (ϕ (nabla b) ⊔ ϕ (delta b)) := by
        rw [hcompl.sup_eq_top]
    _ = (ϕ (nabla a) ⊓ ϕ (nabla b)) ⊔ (ϕ (nabla a) ⊓ ϕ (delta b)) := inf_sup_left ..
    _ = (ϕ (nabla a) ⊓ ϕ (nabla b)) ⊔ ⊥ := by rw [h]
    _ = ϕ (nabla a) ⊓ ϕ (nabla b) := sup_bot_eq _
    _ ≤ ϕ (nabla b) := inf_le_right

/-- **Claim B (per-generator).** If `∇_a ⊓ Δ_b ∈ generalizedClosedStar (kernel ϕ)`,
then `∇_a ⊓ Δ_b ∈ congToIdeal (kernel (ϕ ∘ nablaHom))`. -/
theorem nabla_inf_delta_mem_congToIdeal_kernel_of_mem_star
    (ϕ : CongruenceFrame α →σ M) {a b : α}
    (hmem : nabla a ⊓ delta b ∈
      generalizedClosedStar (kernel ϕ)) :
    nabla a ⊓ delta b ∈ congToIdeal (kernel (ϕ.comp nablaHom)) := by
  -- Step 1: ϕ(∇_a ⊓ Δ_b) = ⊥.
  have hϕj : ϕ (nabla a ⊓ delta b) = ⊥ :=
    map_of_mem_generalizedClosedStar_kernel ϕ hmem
  -- Step 2: ϕ(∇_a) ≤ ϕ(∇_b).
  have hle : ϕ (nabla a) ≤ ϕ (nabla b) :=
    map_nabla_le_of_map_nabla_inf_delta_eq_bot ϕ hϕj
  -- Step 3: ϕ(∇_b) = ϕ(∇_{a ⊔ b}). Since ϕ(∇_{a ⊔ b}) = ϕ(∇_a) ⊔ ϕ(∇_b).
  have hab_eq : ϕ (nabla b) = ϕ (nabla (a ⊔ b)) := by
    rw [nabla_sup, SigmaFrameHom.map_sup]
    exact (sup_eq_right.mpr hle).symm
  -- Step 4: (b, a ⊔ b) ∈ kernel (ϕ ∘ nablaHom).
  have hrel : (kernel (ϕ.comp nablaHom)).rel b (a ⊔ b) := hab_eq
  -- Step 5: generator `Δ_b ⊓ ∇_{a ⊔ b}` is in congToIdeal; it dominates ∇_a ⊓ Δ_b.
  have hgen : delta b ⊓ nabla (a ⊔ b) ∈ congToIdeal (kernel (ϕ.comp nablaHom)) :=
    SigmaIdeal.subset_generated _ ⟨b, a ⊔ b, hrel, rfl⟩
  -- ∇_a ⊓ Δ_b ≤ Δ_b ⊓ ∇_{a ⊔ b}: `Δ_b` part direct, `∇_a ≤ ∇_{a ⊔ b}` via nabla_sup.
  refine (congToIdeal _).down_closed' ?_ hgen
  refine le_inf inf_le_right ?_
  exact inf_le_left.trans (by rw [nabla_sup]; exact le_sup_left)

/-! ### B-direction for arbitrary elements via normal form -/

/-- **B-direction.** `generalizedClosedStar (kernel ϕ) ≤ congToIdeal (kernel (ϕ ∘ nablaHom))`. -/
theorem generalizedClosedStar_kernel_le_congToIdeal_kernel
    (ϕ : CongruenceFrame α →σ M) :
    generalizedClosedStar (kernel ϕ) ≤
      congToIdeal (kernel (ϕ.comp nablaHom)) := by
  intro j hj
  -- Normal form: j = σSup (∇_{a_n} ⊓ Δ_{b_n}).
  obtain ⟨f, hf⟩ := exists_normalForm j
  rw [hf]
  -- Need each summand in congToIdeal (by σSup_mem).
  refine (congToIdeal _).σSup_mem' (fun n => ?_)
  -- Each summand ≤ j ∈ J₁, so by down-closure ∈ J₁.
  have hle : nabla (f n).1 ⊓ delta (f n).2 ≤ j := by
    rw [hf]
    exact SigmaCompleteLattice.le_σSup
      (fun n => nabla (f n).1 ⊓ delta (f n).2) n
  have hmem_J1 : nabla (f n).1 ⊓ delta (f n).2 ∈
      generalizedClosedStar (kernel ϕ) :=
    (generalizedClosedStar (kernel ϕ)).down_closed' hle hj
  exact nabla_inf_delta_mem_congToIdeal_kernel_of_mem_star ϕ hmem_J1

/-! ### Main statement: Lemma 2.57 -/

/-- **Manuell Lemma 2.57 (σ-ideal form).** For any σ-frame hom
`ϕ : 𝔠L →σ M`:
  `generalizedClosedStar (kernel ϕ) = congToIdeal (kernel (ϕ ∘ nablaHom))`
in `SigmaIdeal (CongruenceFrame α)`. -/
theorem generalizedClosedStar_kernel_eq_congToIdeal (ϕ : CongruenceFrame α →σ M) :
    generalizedClosedStar (kernel ϕ) =
      congToIdeal (kernel (ϕ.comp nablaHom)) :=
  le_antisymm
    (generalizedClosedStar_kernel_le_congToIdeal_kernel ϕ)
    (congToIdeal_kernel_le_generalizedClosedStar_kernel ϕ)

/-- **Manuell Lemma 2.57.** `cℓ(ker ϕ) = ∇̃_{ker(ϕ ∘ ∇_•)}` in
`SigmaSublocale (CongruenceFrame α)`. -/
theorem lemma_2_57 (ϕ : CongruenceFrame α →σ M) :
    genClosure (kernel ϕ) =
      generalizedClosed (congToIdeal (kernel (ϕ.comp nablaHom))) := by
  unfold genClosure
  rw [generalizedClosedStar_kernel_eq_congToIdeal]

/-! ### The congruence functor `C` on morphisms

For a σ-frame hom `f : α →σ β` (with `β : SigmaFrame` and `[DecidableEq β]`),
`Cf : CongruenceFrame α →σ CongruenceFrame β` is the unique σ-frame hom sending
`∇_a ↦ ∇_{f a}`, `Δ_a ↦ Δ_{f a}`. Constructed via the universal property `lift`
of `CongruenceFrame α`. -/

section Functor

variable {β : Type v} [SigmaFrame β] [DecidableEq β]

/-- **The congruence functor `C` on morphisms.** `congruenceMap f` is the unique
σ-frame hom `CongruenceFrame α →σ CongruenceFrame β` sending `∇_a ↦ ∇_{f a}` and
`Δ_a ↦ Δ_{f a}`. -/
noncomputable def congruenceMap (f : α →σ β) :
    CongruenceFrame α →σ CongruenceFrame β :=
  lift (nablaHom.comp f) (fun a => delta (f a))
    (fun a => by
      change nabla (f a) ⊓ delta (f a) = ⊥
      exact nabla_inf_delta (f a))
    (fun a => by
      change nabla (f a) ⊔ delta (f a) = ⊤
      exact nabla_sup_delta (f a))

@[simp] theorem congruenceMap_nabla (f : α →σ β) (a : α) :
    congruenceMap f (nabla a) = nabla (f a) :=
  lift_nabla _ _ _ _ a

@[simp] theorem congruenceMap_delta (f : α →σ β) (a : α) :
    congruenceMap f (delta a) = delta (f a) :=
  lift_delta _ _ _ _ a

/-- The key commutation: `Cf ∘ ∇_L = ∇_M ∘ f`. -/
theorem congruenceMap_comp_nablaHom (f : α →σ β) :
    (congruenceMap f).comp nablaHom = (nablaHom : β →σ CongruenceFrame β).comp f := by
  ext a
  change congruenceMap f (nabla a) = nabla (f a)
  exact congruenceMap_nabla f a

/-! ### Manuell Corollary 2.58 -/

/-- **Manuell Corollary 2.58 (first half).** For any σ-frame hom `f : α →σ β`,
  `cℓ(ker (Cf)) = ∇̃_{ker f}`.

Proof: apply Lemma 2.57 to `ϕ = Cf`. Since `Cf ∘ ∇_L = ∇_M ∘ f`, we have
`ker(Cf ∘ ∇_L) = ker(∇_M ∘ f) = ker f` (using injectivity of `∇_M`). -/
theorem genClosure_kernel_congruenceMap (f : α →σ β) :
    genClosure (kernel (congruenceMap f)) =
      generalizedClosed (congToIdeal (kernel f)) := by
  rw [lemma_2_57 (congruenceMap f)]
  congr 2
  -- Need: kernel (Cf ∘ nablaHom_L) = kernel f.
  ext a b
  change congruenceMap f (nabla a) = congruenceMap f (nabla b) ↔ f a = f b
  rw [congruenceMap_nabla, congruenceMap_nabla]
  exact ⟨fun h => nabla_injective h, fun h => congrArg _ h⟩

end Functor

end CongruenceFrame
