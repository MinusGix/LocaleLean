/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegionNulls

/-! # Localizing a law on regions

Cutting by a complemented element preserves the σ-valuation axioms
on a coframe. Continuity on finite filtered families passes to
ordinary cocontinuity of each finite cut and can be checked locally.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation

section Coframe
variable {L : Type*} [Order.Coframe L] (ρ : SigmaValuation L) {A B : L}

theorem cut_sup (k : IsCompl A B) (f : ℕ → L) :
    σSup f ⊓ A = σSup fun n => f n ⊓ A := by
  refine le_antisymm ?_ (σSup_le _ _ fun n => inf_le_inf_right _ (le_σSup f n))
  apply k.le_sup_right_iff_inf_left_le.mp
  exact σSup_le _ _ fun n => k.le_sup_right_iff_inf_left_le.mpr
    (le_σSup (fun i => f i ⊓ A) n)

/-- Restrict a region law to a complemented summand. -/
def cut (k : IsCompl A B) : SigmaValuation L where
  toFun x := ρ (x ⊓ A)
  map_bot' := by simp
  monotone' := fun _ _ l => ρ.mono (inf_le_inf_right A l)
  modular' x y := by rw [ρ.modular,inf_sup_right,inf_inf_inf_comm,inf_idem]
  σcontinuous' f m := by
    rw [cut_sup k]
    exact ρ.σcontinuous (fun _ _ l => inf_le_inf_right _ (m l) :
      Monotone fun i => f i ⊓ A)

@[simp] theorem cut_apply (k : IsCompl A B) (x : L) : ρ.cut k x = ρ (x ⊓ A) := rfl

theorem cut_finite (k : IsCompl A B) (fin : ρ A ≠ ∞) :
    (ρ.cut k).IsFiniteValuation := ⟨by simpa using fin⟩

theorem cut_add (k : IsCompl A B) (x : L) : ρ.cut k x + ρ.cut k.symm x = ρ x := by
  rw [cut_apply,cut_apply,ρ.modular,← inf_sup_left,k.sup_eq_top,
    inf_inf_inf_comm,k.inf_eq_bot,inf_bot_eq,map_bot,add_zero,inf_top_eq]

theorem cut_cocontinuous (h : ρ.IsCocontinuousOnFinite) (k : IsCompl A B)
    (fin : ρ A ≠ ∞) : (ρ.cut k).IsCocontinuous := by
  intro S d ne
  let f (x : L) := x ⊓ A
  have eq : sInf (f '' S) = sInf S ⊓ A := by
    obtain ⟨x,m⟩ := ne
    refine le_antisymm (le_inf (le_sInf fun y l =>
      (sInf_le (Set.mem_image_of_mem f l)).trans inf_le_left)
      ((sInf_le (Set.mem_image_of_mem f m)).trans inf_le_right)) (le_sInf ?_)
    rintro _ ⟨y,l,rfl⟩
    exact inf_le_inf_right _ (sInf_le l)
  obtain ⟨x,m⟩ := ne
  have dir : DirectedOn (· ≥ ·) (f '' S) :=
    d.mono_comp fun _ _ l => inf_le_inf_right _ l
  have e := h _ dir (Set.Nonempty.image f ⟨x,m⟩)
    ⟨_,Set.mem_image_of_mem f m,(ρ.mono inf_le_right).trans_lt (lt_top_iff_ne_top.mpr fin)⟩
  unfold IsCocontinuousOn at *
  rw [eq,iInf_image] at e
  exact e

/-- Uniform approximation on the lower interval of any finite member.
The bound only uses modularity. -/
theorem cut_error {C x : L} (l : x ≤ C) (fin : ρ C ≠ ∞) (A : L) :
    ρ x ≤ ρ (x ⊓ A) + (ρ C - ρ (C ⊓ A)) := by
  have t := ρ.modular_sub (x := x) (inf_le_left : C ⊓ A ≤ C)
    ((ρ.mono inf_le_left).trans_lt (lt_top_iff_ne_top.mpr fin))
  rw [← inf_assoc,inf_eq_left.mpr l,tsub_le_iff_left] at t
  exact t


/-- A family of complemented cuts recovering all prices by supremum
suffices for cocontinuity on every filtered set with a finite member. -/
theorem cocontinuous_of_cuts {ι : Type*} [Nonempty ι] {a b : ι → L}
    (k : ∀ n, IsCompl (a n) (b n))
    (cover : ∀ x, ρ x = ⨆ n, ρ (x ⊓ a n))
    (h : ∀ n, (ρ.cut (k n)).IsCocontinuous) : ρ.IsCocontinuousOnFinite := by
  rintro S dir ne ⟨C,m,fin⟩
  unfold IsCocontinuousOn
  refine le_antisymm (le_iInf₂ fun _ t => ρ.mono (sInf_le t)) ?_
  have z : (⨅ n, ρ C - ρ (C ⊓ a n)) = 0 := by
    rw [← ENNReal.sub_iSup fin.ne,← cover,tsub_self]
  conv_rhs => rw [← add_zero (ρ (sInf S)),← z,ENNReal.add_iInf]
  apply le_iInf
  intro n
  refine le_trans ?_ (add_le_add_left (ρ.mono (inf_le_left :
    sInf S ⊓ a n ≤ sInf S)) _)
  change (⨅ x ∈ S, ρ x) ≤ ρ.cut (k n) (sInf S) + _
  have l := h n S dir ne
  unfold IsCocontinuousOn at l
  rw [l,ENNReal.iInf_add]
  apply le_iInf
  intro x
  rw [ENNReal.iInf_add]
  apply le_iInf
  intro t
  obtain ⟨y,u,j,p⟩ := dir C m x t
  exact (iInf₂_le_of_le y u (ρ.cut_error j fin.ne (a n))).trans
    (add_le_add_left (ρ.mono (inf_le_inf_right _ p)) _)

/-- Additive decomposition transfers cocontinuity. -/
theorem cocontinuous_sum {ν τ : SigmaValuation L} (e : ∀ x, ρ x = ν x + τ x)
    (h : ν.IsCocontinuous) (g : τ.IsCocontinuous) : ρ.IsCocontinuous := by
  intro S d ne
  have p := h S d ne
  have q := g S d ne
  unfold IsCocontinuousOn at *
  simp only [e,p,q]
  have t : (⨅ x : S, ν x) + (⨅ x : S, τ x) = ⨅ x : S, ν x + τ x := by
    apply ENNReal.iInf_add_iInf
    intro i j
    obtain ⟨k,m,l,r⟩ := d _ i.property _ j.property
    exact ⟨⟨k,m⟩,add_le_add (ν.mono l) (τ.mono r)⟩
  simpa only [iInf_subtype] using t

end Coframe

open SigmaSublocale (openSub closedSub openSub_inf openSub_mono inf_openSub_σSup openSub_top)
variable {X : Type*} [SigmaFrame X] (ρ : SigmaValuation (SigmaSublocale X))

theorem cut_opens (u : X) :
    (ρ.cut (openSub_isCompl_closedSub u)).onOpens = ρ.onOpens.restrict u := by
  apply SigmaValuation.ext
  intro x
  change ρ (openSub x ⊓ openSub u) = ρ (openSub (u ⊓ x))
  rw [openSub_inf,inf_comm]

theorem open_exhaustion {u : ℕ → X} (m : Monotone u) (e : σSup u = ⊤)
    (A : SigmaSublocale X) : ρ A = ⨆ n, ρ (A ⊓ openSub (u n)) := by
  have id := inf_openSub_σSup A u
  rw [e,openSub_top,inf_top_eq,SigmaSublocale.iSup_eq_sSup] at id
  exact (congrArg ρ id).trans (ρ.σcontinuous (f := fun n => A ⊓ openSub (u n))
    (fun _ _ h => inf_le_inf_left _ (openSub_mono (m h))))

theorem stable_of_open_cover [ρ.onOpens.IsSigmaFiniteValuation] :
    ρ.StablySigmaContinuous := by
  obtain ⟨u,m,full,fin⟩ := IsSigmaFiniteValuation.exists_cover (μ := ρ.onOpens)
  apply ρ.stablySigmaContinuous_of_exhaustion (u := fun i => openSub (u i))
  · exact fun _ _ le => openSub_mono (m le)
  · exact fin
  · intro Z
    have e := inf_openSub_σSup Z u
    rw [full,openSub_top,inf_top_eq,SigmaSublocale.iSup_eq_sSup] at e
    exact e.symm
  intro i f _
  have e := SigmaSublocale.openSub_inf_iSup (u i) f
  rw [SigmaSublocale.iSup_eq_sSup,SigmaSublocale.iSup_eq_sSup] at e
  exact e

end SigmaValuation
end
