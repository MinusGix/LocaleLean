/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.LocalSwings

/-! # An exact local Cauchy criterion for the current observer

For an L¹-bounded martingale ask only about swings of the original
quotes. The observer may choose different patches at every accuracy.
The resulting real is continuous on that same observation space. On
each open of uniform Cauchy control the convergence is uniform to it.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.ObservationFiltration
open SigmaValuation SigmaCompleteLattice Conditioning Reals
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X Y Z : Type u} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  {μ : SigmaValuation X} [IsFiniteValuation μ] {ν : SigmaValuation Y} [IsFiniteValuation ν]
  {G : ObservationFiltration μ} {s : ℕ → L¹ₗ μ} {x : L¹ₗ μ}
  {b : X →σ Y} {J : Y →σ Z} {F : C Y} {V : Y}

/-- The cover may depend on the accuracy. -/
def LocallyConverges (G : ObservationFiltration μ) (s : ℕ → L¹ₗ μ) (F : C Y) (b : X →σ Y) :
    Prop := ∀ t : ℝ, 0 < t → ∃ W : ℕ → Y, σSup W = ⊤ ∧ ∀ i, G.Within s F b (W i) t

/-- The Cauchy test uses the original finite prices alone. -/
def LocallyCauchy (G : ObservationFiltration μ) (s : ℕ → L¹ₗ μ) (b : X →σ Y) : Prop :=
  ∀ k : ℕ, TailLaw.Deadlines b (G.swings s (1 / (k + 1 : ℝ)))

theorem LocallyConverges.cauchy (mart : G.Martingale s)
    (h : G.LocallyConverges s F b) : G.LocallyCauchy s b := by
  intro k
  obtain ⟨W, cov, ok⟩ := h (1 / (k + 1 : ℝ) / 2) (by positivity)
  exact ⟨W, cov, fun i => (ok i).no_swings mart⟩

theorem RealOn.cauchy (mart : G.Martingale s) (h : G.RealOn s F b V) :
    TailLaw.On (fun k => G.swings s (1 / (k + 1 : ℝ))) b V :=
  fun k => (h (1 / (k + 1 : ℝ) / 2) (by positivity)).no_swings mart

omit [IsFiniteValuation μ] in
/-- On the original space even separate covers for each accuracy
suffice for the divergence sublocale to be empty. -/
theorem LocallyCauchy.divergence_eq_bot (h : G.LocallyCauchy s SigmaFrameHom.id) :
    G.divergence s = ⊥ := by
  apply bot_unique
  apply SigmaSublocale.iSup_le
  intro k
  obtain ⟨W, cov, ok⟩ := h k
  have zero : SigmaSublocale.closedSub (σSup W) ≤ ⊥ := by
    intro U V _
    change U ⊔ σSup W = V ⊔ σSup W
    rw [cov, sup_top_eq, sup_top_eq]
  apply le_trans _ zero
  apply SigmaSublocale.le_closedSub_σSup
  intro i
  obtain ⟨N, hn⟩ := ok i
  apply (SigmaSublocale.iInf_le _ N).trans
  apply (openSub_isCompl_closedSub _).le_right_iff.mpr
  rw [disjoint_iff, ← SigmaSublocale.openSub_inf,
    show G.swings s (1 / (k + 1 : ℝ)) N ⊓ W i = ⊥ from hn,
    SigmaSublocale.openSub_bot]

/-- A single accuracy can be transferred from the Cauchy test to
the real in the Boolean hull, for any patch and any deadline. -/
private theorem local_bounds (fit : IsFitted X) (fy : IsFitted Y)
    (hm : ∀ U, ν (b U) = μ U) (mart : G.Martingale s) (fix : G.condExp x = x)
    (au : G.AlmostUniformly s x) :
    let J := embed ν fy
    let K := J.comp b
    let km : ∀ U, mass ν fy (K U) = μ U := fun U => (mass_embed ν fy _).trans (hm U)
    ∃ F : C (Hull ν fy), Version K km x F ∧
      ∀ (V : Y) {N : ℕ} {r t : ℝ}, r < t → b (G.swings s r N) ⊓ V = ⊥ →
        G.Within s F K (J V) t := by
  intro J K km
  have dec (U) : IsComplemented (K U) := complemented ν fy (b U)
  obtain ⟨F, ver⟩ := exists_of_complements K km dec (faithful ν fy) x
  choose U small ok using fun i : ℕ => au (1 / (i + 1 : ℝ)) (by positivity)
  obtain ⟨W, cov, cp⟩ := cover_complements (faithful ν fy) K km small (fun i => dec (U i))
  have good (i) : G.RealOn s F K (W i) := by
    apply StableOn.real fit (faithful ν fy) mart fix ver
    intro t ht
    obtain ⟨N, hn⟩ := ok i t ht
    exact ⟨N, fun n en m em j hit => hn n en m em j fun le =>
      hit ((cp i).disjoint.mono_left (K.monotone le)).eq_bot⟩
  refine ⟨F, ver, ?_⟩
  intro V N r t lt off
  apply within_of_no_swings mart cov good (N := N) lt
  change J (b _) ⊓ J V = ⊥
  rw [← J.map_inf, off, J.map_bot]

/-- The limit is already continuous for the observer who can certify
the Cauchy estimates, even with different covers at different scales.
The same real works on every patch with uniform control. -/
theorem LocallyCauchy.version (h : G.LocallyCauchy s b)
    (fit : IsFitted X) (fy : IsFitted Y) (faith : Random.IsFaithful ν)
    (hm : ∀ U, ν (b U) = μ U) (mart : G.Martingale s)
    (fix : G.condExp x = x) (au : G.AlmostUniformly s x) :
    ∃ f : C Y, Version b hm x f ∧ G.LocallyConverges s f b ∧
      ∀ V, G.RealOn s f b V ↔ TailLaw.On (fun k => G.swings s (1 / (k + 1 : ℝ))) b V := by
  let J := embed ν fy
  let K := J.comp b
  have km (U) : mass ν fy (K U) = μ U := (mass_embed ν fy _).trans (hm U)
  have inj : Function.Injective J := injective_of_faithful ν fy faith
  obtain ⟨F, ver, step⟩ := local_bounds fit fy hm mart fix au
  have localCover (t : ℝ) (ht : 0 < t) :
      ∃ V : ℕ → Y, σSup V = ⊤ ∧ ∀ i, G.Within s F K (J (V i)) t := by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt ht
    obtain ⟨W, cov, ok⟩ := h k
    refine ⟨W, cov, fun i => ?_⟩
    obtain ⟨N, hn⟩ := ok i
    exact step _ hk hn
  obtain ⟨f, eq⟩ := Within.descend (G := G) (s := s) (b := b) (F := F) inj localCover
  have v : Version b hm x f := Version.reflect J (mass_embed ν fy) K km (fun _ => rfl)
    (eq.symm ▸ ver)
  refine ⟨f, v, ?_, fun V => ⟨RealOn.cauchy mart, ?_⟩⟩
  · intro t ht
    obtain ⟨W, cov, ok⟩ := localCover t ht
    refine ⟨W, cov, fun i => Within.reflect inj ?_⟩
    rw [eq]
    exact ok i
  intro ok t pos
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt pos
  obtain ⟨N, hn⟩ := ok k
  apply Within.reflect inj
  rw [eq]
  exact step _ hk hn

/-- Local uniform Cauchy estimates, with the cover allowed to depend
on the error, characterize local convergence to a continuous version
of the almost sure limit on this very refinement. -/
theorem Martingale.locally_cauchy_iff (mart : G.Martingale s) {B : ℝ}
    (hb : ∀ n, ‖s n‖ ≤ B) (fit : IsFitted X) (fy : IsFitted Y)
    (faith : Random.IsFaithful ν) (hm : ∀ U, ν (b U) = μ U) :
    G.LocallyCauchy s b ↔
      ∃ (x : L¹ₗ μ) (f : C Y), ‖x‖ ≤ B ∧ G.condExp x = x ∧ G.AlmostUniformly s x ∧
        Version b hm x f ∧ G.LocallyConverges s f b := by
  constructor
  · intro h
    obtain ⟨x, norm, fix, au⟩ := mart.almost_sure hb
    obtain ⟨f, ver, ok, _⟩ := h.version fit fy faith hm mart fix au
    exact ⟨x, f, norm, fix, au, ver, ok⟩
  rintro ⟨_, _, _, _, _, _, ok⟩
  exact ok.cauchy mart

/-- When there is one fixed cover, the very same patches give uniform
convergence and remove the original divergence sublocale. -/
theorem Martingale.cover_cauchy_iff (mart : G.Martingale s) {B : ℝ}
    (hb : ∀ n, ‖s n‖ ≤ B) (fit : IsFitted X) (fy : IsFitted Y)
    (faith : Random.IsFaithful ν) (hm : ∀ U, ν (b U) = μ U)
    {W : ℕ → Y} (cov : σSup W = ⊤) :
    (∀ i, TailLaw.On (fun k => G.swings s (1 / (k + 1 : ℝ))) b (W i)) ↔
      SigmaSublocale.pullback b (G.divergence s) = ⊥ ∧
      ∃ (x : L¹ₗ μ) (f : C Y), ‖x‖ ≤ B ∧ G.condExp x = x ∧ G.AlmostUniformly s x ∧
        Version b hm x f ∧ ∀ i, G.RealOn s f b (W i) := by
  constructor
  · intro h
    have c : G.LocallyCauchy s b := fun k => ⟨W, cov, fun i => h i k⟩
    obtain ⟨x, norm, fix, au⟩ := mart.almost_sure hb
    obtain ⟨f, ver, _, ok⟩ := c.version fit fy faith hm mart fix au
    exact ⟨TailLaw.remove_of_cover cov h, x, f, norm, fix, au, ver,
      fun i => (ok _).mpr (h i)⟩
  rintro ⟨_, _, _, _, _, _, _, ok⟩ i
  exact (ok i).cauchy mart

end
end LocaleLean.Integration.ObservationFiltration
