import Curvature.Registration.BoostImprovement.Slice

/-!
# Boost estimates on nested graph slices

The vertical interval above any slice stays inside the same branch
at fixed spatial positions. This gives the two fourth norms for the
ball estimate in Lemma 32.27 (`st:fd034-2:boost-improvement`).
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology

noncomputable section

namespace Curvature.Registration.BoostImprovement

open Harmonic (X)
open Temporal (Model)

variable {a s t r : ℝ} {p : CapParameters}

theorem slice_mem (hs : s ∈ Ioc a 0) {x : X} (hx : x ∈ ball (0:X) (p.r s)) :
    (s,x) ∈ p.E a :=
  ⟨hs,mem_ball_zero_iff.mp hx⟩

theorem nested (p : CapParameters) (h : t ≤ s) : p.r t ≤ p.r s :=
  add_le_add_right (mul_le_mul_of_nonneg_left h p.Cb_pos.le) _

theorem cylinder (p : CapParameters) (ht : t ∈ Ioc a 0) :
    Icc t 0 ×ˢ ball (0:X) (p.r t) ⊆ p.E a :=
  fun _ hz => slice_mem ⟨ht.1.trans_le hz.1.1,hz.1.2⟩
    (ball_subset_ball (nested p hz.1.1) hz.2)

theorem duration (ha : p.b₀ ≤ a) (ht : t ∈ Ioc a 0) : 0 - t ≤ 1/12 := by
  have hh := (le_max_right (-p.ℓ) (-p.c)).trans (ha.trans ht.1.le)
  linarith [show p.c ≤ 1/12 from min_le_left _ _]

variable {u : Model → ℝ}

theorem column_derivative (ht : t ∈ Ioc a 0) (hu : ContDiffOn ℝ 1 u (p.E a))
    {x : X} (hx : x ∈ ball (0:X) (p.r t)) (hs : s ∈ Ioo t 0) :
    HasDerivAt (fun v => u (v,x)) (fderivWithin ℝ u (p.E a) (s,x) (1,0)) s := by
  have hh : ∀ᶠ v in 𝓝 s, (v,x) ∈ p.E a :=
    eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun _ hv => cylinder p ht ⟨hv,hx⟩
  exact ((hu.differentiableOn one_ne_zero _ hh.self_of_nhds).hasFDerivWithinAt).comp_hasDerivAt
    (f := fun v => (v,x)) s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x)) hh

private theorem scalar_height {f : ℝ → ℝ} (ht : t ≤ 0) (hd : 0-t ≤ 1/12)
    (hc : ContinuousOn f (Icc t 0)) (hz : f 0 = 0)
    (hf : ∀ s ∈ Ioo t 0, ∃ d ∈ Ioc (0:ℝ) 3, HasDerivAt f d s) : -(1/4) ≤ f t := by
  have h : ‖f 0 - f t‖ ≤ ∫ _ in t..(0:ℝ), (3:ℝ) := by
    refine norm_sub_le_integral_of_norm_deriv_le_of_le (B := fun _ => 3) ht hc
      (fun s hs => ?_) (.of_forall fun s hs => ?_) intervalIntegrable_const
    · obtain ⟨_,_,hh⟩ := hf s hs
      exact hh.differentiableAt.differentiableWithinAt
    · obtain ⟨d,h₁,h₂⟩ := hf s hs
      rw [h₂.deriv,Real.norm_of_nonneg h₁.1.le]
      exact h₁.2
  rw [hz,zero_sub,norm_neg,Real.norm_eq_abs,intervalIntegral.integral_const,smul_eq_mul] at h
  linarith only [(abs_le.mp h).1,hd]

theorem height_bound (ha : p.b₀ ≤ a) (ht : t ∈ Ioc a 0)
    (hu : ContDiffOn ℝ 1 u (p.E a)) (hz : ∀ z ∈ p.E a, z.1 = 0 → u z = 0)
    (hd : ∀ z ∈ p.E a, fderivWithin ℝ u (p.E a) z (1,0) ∈ Ioc 0 3)
    {x : X} (hx : x ∈ ball (0:X) (p.r t)) : -(1/4) ≤ u (t,x) := by
  have hc : ContinuousOn (fun s : ℝ => u (s,x)) (Icc t 0) :=
    hu.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hs => cylinder p ht ⟨hs,hx⟩
  have hx' : (0,x) ∈ p.E a := cylinder p ht ⟨right_mem_Icc.mpr ht.2,hx⟩
  apply scalar_height ht.2 (duration ha ht) hc (hz (0,x) hx' rfl)
  intro s hs
  have hs' : (s,x) ∈ p.E a := cylinder p ht ⟨Ioo_subset_Icc_self hs,hx⟩
  exact ⟨_,hd (s,x) hs',column_derivative ht hu hx hs⟩

def vertical (p : CapParameters) (a : ℝ) (u : Model → ℝ) (z : Model) :=
  |fderivWithin ℝ u (p.E a) z (1,0)|

local notation "μ" => volume.restrict (ball (0:X) r)

/-- The two comparison lengths are allowed to change with the slice. -/
def SliceEstimate (p : CapParameters) (a : ℝ) (u : Model → ℝ) (s r : ℝ) : Prop :=
  let μᵣ := volume.restrict (ball (0:X) r)
  ∃ k q : X → ℝ, MemLp k 4 μᵣ ∧ lpNorm k 4 μᵣ ≤ p.G^(3/8:ℝ)*p.κ ∧
    MemLp q 4 μᵣ ∧ lpNorm q 4 μᵣ ≤ p.K₄*p.η ∧
    ∀ x ∈ ball (0:X) r,
      vertical p a u (s,x) ≤ 2 * majorant p k q x ∧
      ∀ v : X, |fderivWithin ℝ u (p.E a) (s,x) (0,v)| ≤ √p.G * majorant p k q x * ‖v‖

theorem vertical_norm (hD : UniqueDiffOn ℝ (p.E a)) (hu : ContDiffOn ℝ 1 u (p.E a))
    (hs : s ∈ Ioc a 0) (hr : r ≤ p.r s) (hR : r ≤ p.R)
    (he : SliceEstimate p a u s r) :
    MemLp (fun x => vertical p a u (s,x)) 4 μ ∧
      lpNorm (fun x => vertical p a u (s,x)) 4 μ ≤ 2 * (p.G^(3/8:ℝ)*size p) := by
  obtain ⟨k,q,hk,hk',hq,hq',hd⟩ := he
  obtain ⟨hV,hV'⟩ := majorant_bound p hR hk hk' hq hq'
  have hc : ContinuousOn (vertical p a u) (p.E a) :=
    ((hu.continuousOn_fderivWithin hD le_rfl).clm_apply continuousOn_const).abs
  refine derivative_bound p (by norm_num : (0:ℝ) ≤ 2) ?_ hV hV' (fun x hx => ?_)
  · exact (hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => slice_mem hs (ball_subset_ball hr hx))).aestronglyMeasurable measurableSet_ball
  · rw [vertical,Real.norm_eq_abs,abs_abs]
    exact (hd x hx).1

theorem horizontal_norm (hu : ContDiffOn ℝ 1 u (p.E a)) (hs : s ∈ Ioc a 0)
    (hr : r ≤ p.r s) (hR : r ≤ p.R) (he : SliceEstimate p a u s r) :
    let f := fun x => u (s,x)
    ContDiffOn ℝ 1 f (ball 0 r) ∧ MemLp (fderiv ℝ f) 4 μ ∧
      lpNorm (fderiv ℝ f) 4 μ ≤ p.G^(7/8:ℝ)*size p := by
  let i : X → Model := fun x => (s,x)
  have hi : MapsTo i (ball 0 r) (p.E a) := fun _ hx => slice_mem hs (ball_subset_ball hr hx)
  have hf : ContDiffOn ℝ 1 (u ∘ i) (ball 0 r) :=
    hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn hi
  refine ⟨hf,?_⟩
  obtain ⟨k,q,hk,hk',hq,hq',hd⟩ := he
  obtain ⟨hV,hV'⟩ := majorant_bound p hR hk hk' hq hq'
  have hpow : √p.G * (p.G^(3/8:ℝ)*size p) = p.G^(7/8:ℝ)*size p := by
    rw [← mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_add p.G_pos]
    norm_num
  rw [← hpow]
  refine derivative_bound p (Real.sqrt_nonneg _)
    ((hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).aestronglyMeasurable
      measurableSet_ball) hV hV' ?_
  intro x hx
  have hi' : HasFDerivAt i (ContinuousLinearMap.inr ℝ ℝ X) x :=
    (hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hasFDerivAt_id _)
  have hh := (hu.differentiableOn one_ne_zero _ (hi hx)).hasFDerivWithinAt.comp_hasFDerivAt
    x hi' (eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ hy => hi hy)
  change ‖fderiv ℝ (u ∘ i) x‖ ≤ _
  rw [hh.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound
  · simpa only [norm_zero,mul_zero] using
      (show 0 ≤ √p.G * majorant p k q x from mul_nonneg (Real.sqrt_nonneg _) (by
        have hh' := (hd x hx).1
        linarith [show 0 ≤ vertical p a u (s,x) from abs_nonneg _]))
  · intro v
    rw [Real.norm_eq_abs]
    exact (hd x hx).2 v

end Curvature.Registration.BoostImprovement
