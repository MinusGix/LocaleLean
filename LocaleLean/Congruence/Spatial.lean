/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Congruence.GeneralizedClosed
import LocaleLean.Congruence.Dense

/-!
# Manuell §4.1 — Spatial σ-frames and prime σ-ideals (foundational layer)

We formalize the definitional layer of Manuell's §4.1 for the σ-frame case
(κ = ω₁):

* **Definition 4.2**: a σ-ideal `I` is *prime* if it is proper and
  `x ⊓ y ∈ I → x ∈ I ∨ y ∈ I`.
* **Lemma 4.3**: `I` is a prime σ-ideal iff it is a prime element of the
  complete lattice `SigmaIdeal α` (`J ⊓ K ≤ I → J ≤ I ∨ K ≤ I`).
* **Definition 4.4 / Prop 4.5**: `α` is *spatial* iff every principal σ-ideal
  is the meet of the prime σ-ideals containing it. We take Prop 4.5 as the
  definition, since it is frame-theoretic and does not require building the
  space of points `ΣL`.

Deeper results — Lemma 4.9 (primes of `𝔠L` ↔ prime σ-ideals), Lemma 4.11
(L spatial ↔ `iInf` of primes in 𝔠L is `⊥`), Theorem 4.15 (`Ω(L/C) ≅ L/σ(C)`)
— require the `𝔠L`/`SigmaSublocale` dictionary and are deferred.

## References

* Manuell, *Congruence frames of frames and κ-frames*, §4.1.
-/

universe u

namespace SigmaIdeal

variable {α : Type u} [SigmaFrame α]

/-! ### Prime σ-ideals (Def 4.2) -/

/-- A σ-ideal is *proper* if it is not the top element (equivalently, does not
contain `⊤`). -/
def IsProper (I : SigmaIdeal α) : Prop := (⊤ : α) ∉ I

theorem isProper_iff_ne_top {I : SigmaIdeal α} : IsProper I ↔ I ≠ ⊤ := by
  refine ⟨fun h hIT => h ?_, fun h h' => h ?_⟩
  · rw [hIT]; exact mem_top ⊤
  · apply SetLike.ext'
    ext x
    refine ⟨fun _ => mem_top x, fun _ => ?_⟩
    exact I.down_closed' (le_top : x ≤ ⊤) h'

/-- A σ-ideal is *prime* (Manuell Def 4.2) if it is proper and `x ⊓ y ∈ I`
implies `x ∈ I ∨ y ∈ I`. -/
structure IsPrime (I : SigmaIdeal α) : Prop where
  proper : IsProper I
  mem_or_mem : ∀ {x y : α}, x ⊓ y ∈ I → x ∈ I ∨ y ∈ I

/-! ### Lemma 4.3 — prime σ-ideal ↔ prime element of the σ-ideal lattice -/

/-- If `I` is a prime σ-ideal and `J ⊓ K ≤ I`, then `J ≤ I` or `K ≤ I`.

This is the lattice-theoretic primeness condition on the complete lattice
`SigmaIdeal α` (our meet `⊓` is intersection of carriers). -/
theorem IsPrime.inf_le_imp {I : SigmaIdeal α} (hI : IsPrime I) {J K : SigmaIdeal α}
    (hJK : J ⊓ K ≤ I) : J ≤ I ∨ K ≤ I := by
  -- Classical dichotomy: either every `j ∈ J` is in `I`, or some `j ∈ J` is not.
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨hJ_not_le, hK_not_le⟩ := hcon
  -- Pick witnesses: `j ∈ J \ I`, `k ∈ K \ I`.
  rw [SetLike.le_def] at hJ_not_le hK_not_le
  push_neg at hJ_not_le hK_not_le
  obtain ⟨j, hjJ, hjI⟩ := hJ_not_le
  obtain ⟨k, hkK, hkI⟩ := hK_not_le
  -- Then `j ⊓ k ∈ J ⊓ K ≤ I`.
  have hjk : j ⊓ k ∈ J ⊓ K := mem_inf.mpr
    ⟨J.down_closed' inf_le_left hjJ, K.down_closed' inf_le_right hkK⟩
  have hjk_I : j ⊓ k ∈ I := hJK hjk
  -- Primeness forces `j ∈ I` or `k ∈ I`, contradicting both witnesses.
  rcases hI.mem_or_mem hjk_I with h | h
  · exact hjI h
  · exact hkI h

/-- Conversely, if the lattice-primeness holds then `I` is prime as a σ-ideal. -/
theorem IsPrime.of_inf_le_imp {I : SigmaIdeal α} (hProper : IsProper I)
    (hlat : ∀ {J K : SigmaIdeal α}, J ⊓ K ≤ I → J ≤ I ∨ K ≤ I) : IsPrime I where
  proper := hProper
  mem_or_mem {x y} hxy := by
    -- Apply `hlat` to principal ideals `principal x` and `principal y`.
    have hJK : principal x ⊓ principal y ≤ I := by
      intro z hz
      rw [mem_inf] at hz
      obtain ⟨hzx, hzy⟩ := hz
      rw [mem_principal] at hzx hzy
      -- `z ≤ x` and `z ≤ y`, so `z ≤ x ⊓ y ∈ I`.
      exact I.down_closed' (le_inf hzx hzy) hxy
    rcases hlat hJK with h | h
    · left; exact h (mem_principal.mpr le_rfl)
    · right; exact h (mem_principal.mpr le_rfl)

/-- **Manuell Lemma 4.3** (σ-frame case). A σ-ideal `I` is prime iff it is a
prime element of the complete lattice `SigmaIdeal α`. -/
theorem isPrime_iff {I : SigmaIdeal α} :
    IsPrime I ↔ IsProper I ∧
      ∀ {J K : SigmaIdeal α}, J ⊓ K ≤ I → J ≤ I ∨ K ≤ I := by
  refine ⟨fun h => ⟨h.proper, fun {_ _} => h.inf_le_imp⟩, fun ⟨hp, hl⟩ => ?_⟩
  exact IsPrime.of_inf_le_imp hp hl

end SigmaIdeal

/-! ### Spatial σ-frames (Def 4.4, via Prop 4.5 characterization) -/

/-- A σ-frame `α` is *spatial* if every principal σ-ideal is the meet of the
prime σ-ideals containing it.

This is Manuell's Prop 4.5 characterization, which we take as the working
definition. The original Def 4.4 goes through the space `ΣL` of points; the two
are equivalent (for σ-frames, κ = ω₁). -/
def IsSpatialσFrame (α : Type u) [SigmaFrame α] : Prop :=
  ∀ a : α, SigmaIdeal.principal a =
    InfSet.sInf {I : SigmaIdeal α | SigmaIdeal.IsPrime I ∧ SigmaIdeal.principal a ≤ I}

namespace IsSpatialσFrame

variable {α : Type u} [SigmaFrame α]

/-- In a spatial σ-frame, `x ≤ a` iff `x` belongs to every prime σ-ideal
containing `a`. -/
theorem mem_forall_prime_iff_le (h : IsSpatialσFrame α) (a x : α) :
    (∀ I : SigmaIdeal α, SigmaIdeal.IsPrime I → SigmaIdeal.principal a ≤ I → x ∈ I) ↔
    x ≤ a := by
  refine ⟨fun hforall => ?_, fun hx I _ hI => I.down_closed' hx
    (hI (SigmaIdeal.mem_principal.mpr le_rfl))⟩
  have hprinc := h a
  -- `x ∈ principal a ↔ x ∈ sInf {I | IsPrime I ∧ principal a ≤ I}`.
  have hxmem : x ∈ SigmaIdeal.principal a := by
    rw [hprinc]
    exact fun I hI => hforall I hI.1 hI.2
  exact SigmaIdeal.mem_principal.mp hxmem

end IsSpatialσFrame

/-! ### Lemma 4.10 — `clearCongr P` for prime `P`

For a prime σ-ideal `P`, the "clear congruence" `∂_P = clearCongr P` simplifies:
it identifies `x` and `y` exactly when they have the same `P`-membership status.
This is the technical core of Lemma 4.10 and a prerequisite for Lemma 4.9. -/

namespace SigmaSublocale

variable {α : Type u} [SigmaFrame α]

/-- **Manuell Lemma 4.10.** When `P` is prime, `clearCongr P` relates `x, y` iff
`x ∈ P ↔ y ∈ P`. -/
theorem clearCongr_rel_of_prime {P : SigmaIdeal α} (hP : SigmaIdeal.IsPrime P)
    (x y : α) : (clearCongr P).rel x y ↔ (x ∈ P ↔ y ∈ P) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- Instantiate `h` at `z = ⊤` and use `x ⊓ ⊤ = x`, `y ⊓ ⊤ = y`.
    have := h ⊤
    simpa using this
  · -- Suppose `x ∈ P ↔ y ∈ P`. Show `∀ z, x ⊓ z ∈ P ↔ y ⊓ z ∈ P` using primeness.
    intro z
    refine ⟨fun hxz => ?_, fun hyz => ?_⟩
    · -- `x ⊓ z ∈ P`. Primeness: `x ∈ P ∨ z ∈ P`.
      rcases hP.mem_or_mem hxz with hx | hz
      · exact P.down_closed' inf_le_left (h.mp hx)
      · exact P.down_closed' inf_le_right hz
    · rcases hP.mem_or_mem hyz with hy | hz
      · exact P.down_closed' inf_le_left (h.mpr hy)
      · exact P.down_closed' inf_le_right hz

end SigmaSublocale

/-! ### Lemma 4.11 — spatiality via clear congruences of primes

Manuell's Lemma 4.11 says `L` is spatial iff `⋀_{P prime} ∂_P = 0` in `𝔠L`.
Translating across the order convention (Manuell `0` = our `⊤`, Manuell `⋀` =
our `sSup`) and using Lemma 4.10 (`clearCongr_rel_of_prime`), this becomes:
the σ-sublocales `clearCongr P` for prime `P` jointly *separate* points of
`L` — i.e., their `sSup` is `⊤` (the total congruence). -/

namespace SigmaIdeal

variable {α : Type u} [SigmaFrame α]

/-- A principal σ-ideal is contained in `P` iff its generator is in `P`. -/
@[simp] theorem principal_le_iff {a : α} {P : SigmaIdeal α} :
    principal a ≤ P ↔ a ∈ P :=
  ⟨fun h => h (mem_principal.mpr le_rfl),
   fun ha _ hx => P.down_closed' (mem_principal.mp hx) ha⟩

end SigmaIdeal

namespace IsSpatialσFrame

variable {α : Type u} [SigmaFrame α]

/-- **Manuell Lemma 4.11** (algebraic form). A σ-frame `α` is spatial iff
elements are determined by their membership in prime σ-ideals. -/
theorem iff_forall_prime_iff :
    IsSpatialσFrame α ↔
      ∀ a b : α, (∀ P : SigmaIdeal α, SigmaIdeal.IsPrime P → (a ∈ P ↔ b ∈ P)) →
        a = b := by
  refine ⟨fun hspat a b h => ?_, fun h a => ?_⟩
  · -- Spatial ⇒ membership in primes determines elements: show a ≤ b and b ≤ a.
    have hab : a ≤ b := by
      rw [← hspat.mem_forall_prime_iff_le b a]
      intro P hP hPb
      exact (h P hP).mpr (hPb (SigmaIdeal.mem_principal.mpr le_rfl))
    have hba : b ≤ a := by
      rw [← hspat.mem_forall_prime_iff_le a b]
      intro P hP hPa
      exact (h P hP).mp (hPa (SigmaIdeal.mem_principal.mpr le_rfl))
    exact le_antisymm hab hba
  · -- Converse: every principal σ-ideal is the meet of primes containing it.
    apply le_antisymm
    · -- `principal a ≤ sInf {P prime | principal a ≤ P}`.
      exact le_sInf (fun _ hP => hP.2)
    · -- For the reverse, take `x` in the meet. Show `x ≤ a` via the hypothesis
      -- applied to `a` and `a ⊔ x`.
      intro x hx
      rw [SigmaIdeal.mem_principal]
      have hax : a = a ⊔ x := by
        apply h
        intro P hP
        refine ⟨fun haP => ?_, fun haxP => P.down_closed' le_sup_left haxP⟩
        -- `a ∈ P` ⇒ `principal a ≤ P` ⇒ `x ∈ P` (since `x` is in the meet)
        --        ⇒ `a ⊔ x ∈ P`.
        have hprinc : SigmaIdeal.principal a ≤ P :=
          SigmaIdeal.principal_le_iff.mpr haP
        have hxP : x ∈ P := hx P ⟨hP, hprinc⟩
        exact P.sup_mem haP hxP
      -- `a = a ⊔ x` gives `x ≤ a`.
      exact le_sup_right.trans hax.symm.le

end IsSpatialσFrame

/-- Sublocale-level form of Lemma 4.11 (using Lemma 4.10): `α` is spatial iff
the σ-sublocales `clearCongr P` for prime `P` jointly equal `⊤` (the total
congruence, identifying nothing). In Manuell's order this is `⋀_{P prime} ∂_P = 0`. -/
theorem isSpatialσFrame_iff_sSup_clearCongr_prime {α : Type u} [SigmaFrame α] :
    IsSpatialσFrame α ↔
      SigmaSublocale.sSup
        {Y : SigmaSublocale α | ∃ P : SigmaIdeal α,
          SigmaIdeal.IsPrime P ∧ Y = clearCongr P} = ⊤ := by
  rw [IsSpatialσFrame.iff_forall_prime_iff]
  refine ⟨fun h => ?_, fun h a b hab => ?_⟩
  · -- Forward: show the sSup equals `total` by extensionality on its relation.
    apply SigmaSublocale.ext
    intro a b
    refine ⟨fun hab => h a b (fun P hP => ?_), fun hab _ ⟨P, hP, hYP⟩ => ?_⟩
    · have := hab (clearCongr P) ⟨P, hP, rfl⟩
      exact (SigmaSublocale.clearCongr_rel_of_prime hP a b).mp this
    · subst hYP; subst hab
      exact (clearCongr P).refl a
  · -- Converse: `sSup = ⊤` means equality of relations, so `Eq` holds.
    have hrel : (SigmaSublocale.sSup
        {Y : SigmaSublocale α | ∃ P : SigmaIdeal α,
          SigmaIdeal.IsPrime P ∧ Y = clearCongr P}).rel a b := by
      intro Y ⟨P, hP, hYP⟩
      subst hYP
      exact (SigmaSublocale.clearCongr_rel_of_prime hP a b).mpr (hab P hP)
    -- After rewriting via h, the relation is `Eq`, so a = b.
    have : (⊤ : SigmaSublocale α).rel a b := h ▸ hrel
    exact this
