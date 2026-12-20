import Curvature.Harmonic.Change
import Curvature.Harmonic.Buffer

/-!
# Length estimates inside a chart with a metric comparison

`sc:harmonic:chart-ball`, items (1) and (3). Only paths with
length strictly below the available margin are used in the lower
estimate. No minimizer of the distance is assumed.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

open Atlas
local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {p q z : M} {χ : OpenPartialHomeomorph M X}
    {Q r : ℝ} (hg : IsRiemannian I g)

theorem speed_bound (hχ : χ ∈ maximalAtlas I ∞ M) (hq : 0 < Q) (hc : Comparison g χ Q)
    {γ : ℝ → M} {t : ℝ} (ht : γ t ∈ χ.source) (hd : MDifferentiableAt 𝓘(ℝ) I γ t) :
    ‖deriv (χ ∘ γ) t‖ / Real.sqrt Q ≤ hg.speed γ t := by
  let v := mfderiv 𝓘(ℝ) I γ t 1
  have he : deriv (χ ∘ γ) t = differential hχ ht v := by
    have H := mfderiv_comp t ((contMDiffAt_of_mem_maximalAtlas hχ ht).mdifferentiableAt (by simp)) hd
    rw [mfderiv_eq_fderiv] at H
    exact DFunLike.congr_fun H 1
  have hl := (hc _ (χ.map_source ht) (differential hχ ht v)).1
  rw [coefficients_apply hχ ht, ContinuousLinearEquiv.symm_apply_apply] at hl
  rw [hg.speed_eq, he, div_eq_inv_mul]
  simpa only [Real.sqrt_mul (inv_nonneg.mpr hq.le), Real.sqrt_inv,
    Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hl

theorem coordinate_length (hχ : χ ∈ maximalAtlas I ∞ M) (hq : 0 < Q) (hc : Comparison g χ Q)
    {γ : ℝ → M} (hs : MapsTo γ (Icc 0 1) χ.source)
    (hd : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1)) :
    ENNReal.ofReal (‖χ (γ 1) - χ (γ 0)‖ / Real.sqrt Q) ≤ hg.elength γ 0 1 := by
  have hu : ContDiffOn ℝ 1 (χ ∘ γ) (Icc 0 1) := contMDiffOn_iff_contDiffOn.mp
    (((contMDiffOn_of_mem_maximalAtlas hχ).of_le (by simp)).comp hd hs)
  let v := derivWithin (χ ∘ γ) (Icc 0 1)
  have hv : ContinuousOn v (Icc 0 1) :=
    hu.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hi : IntegrableOn v (Icc 0 1) volume := hv.integrableOn_compact isCompact_Icc
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : v t = deriv (χ ∘ γ) t :=
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have hder (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivWithinAt (χ ∘ γ) (v t) (Ioi t) t := by
    rw [he t ht]
    exact ((hu.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivAt.hasDerivWithinAt
  have hf := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hu.continuousOn
    hder ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hi)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hf
  have hg' := hg.integrableOn_speed zero_le_one hd
  rw [hg.elength_of_integrable hg']
  apply ENNReal.ofReal_le_ofReal
  change ‖(χ ∘ γ) 1 - (χ ∘ γ) 0‖ / Real.sqrt Q ≤ _
  rw [← hf]
  refine (div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) (Real.sqrt_nonneg _)).trans ?_
  rw [← integral_div]
  apply integral_mono_ae (hi.norm.div_const _) hg'
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  change ‖v t‖ / Real.sqrt Q ≤ _
  rw [he _ ht]
  exact speed_bound hg hχ hq hc (hs (Ioo_subset_Icc_self ht))
    ((hd.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero)

theorem lower_distance (hχ : χ ∈ maximalAtlas I ∞ M) (hq : 0 < Q) (hc : Comparison g χ Q)
    (hs : χ.source = hg.spatialBall p r) {a : ℝ}
    (hm : hg.edist p q + ENNReal.ofReal a ≤ ENNReal.ofReal r)
    (hd : hg.edist q z < ENNReal.ofReal a) :
    ENNReal.ofReal (‖χ z - χ q‖ / Real.sqrt Q) ≤ hg.edist q z := by
  by_contra! hlt
  obtain ⟨γ,hq₀,hz,hγ,hl⟩ := hg.exists_smooth_lt (lt_min hd hlt)
  have hi : MapsTo γ (Icc 0 1) χ.source := by
    intro t ht
    rw [hs]
    have h₁ := hg.edist_le_elength ht.1 (hγ.mono (Icc_subset_Icc le_rfl ht.2))
    rw [hq₀] at h₁
    have h₂ : hg.elength γ 0 t ≤ hg.elength γ 0 1 := by
      rw [← hg.elength_add γ ht.1 ht.2]; exact le_self_add
    have hfin : hg.edist p q ≠ ⊤ :=
      ((show hg.edist p q ≤ hg.edist p q + ENNReal.ofReal a from le_self_add).trans_lt (hm.trans_lt ENNReal.ofReal_lt_top)).ne
    exact (hg.edist_triangle p q _).trans_lt
      ((ENNReal.add_lt_add_left hfin (h₁.trans_lt (h₂.trans_lt (lt_min_iff.mp hl).1))).trans_le hm)
  have hbound := coordinate_length hg hχ hq hc hi hγ
  rw [hq₀,hz] at hbound
  exact (lt_min_iff.mp hl).2.not_ge hbound

theorem upper_inclusion [T2Space M] (hχ : χ ∈ maximalAtlas I ∞ M) (hq : 0 < Q)
    (hc : Comparison g χ Q) (hs : χ.source = hg.spatialBall p r) (hp : χ p = 0)
    (hz : z ∈ χ.source) :
    ‖χ z‖ ≤ Real.sqrt Q * (hg.edist p z).toReal ∧ ‖χ z‖ < Real.sqrt Q * r := by
  have hd : hg.edist p z < ENNReal.ofReal r := show z ∈ hg.spatialBall p r from hs ▸ hz
  have he := lower_distance hg hχ hq hc hs (q := p) (a := r) (by
    letI := hg.emetric
    rw [show hg.edist p p = 0 from edist_self p, zero_add]) hd
  rw [hp,sub_zero] at he
  have hle := ENNReal.toReal_mono (hd.trans_le le_top).ne he
  rw [ENNReal.toReal_ofReal (by positivity), div_le_iff₀ (Real.sqrt_pos.mpr hq), mul_comm] at hle
  exact ⟨hle, hle.trans_lt (mul_lt_mul_of_pos_left
    ((ENNReal.lt_ofReal_iff_toReal_lt (hd.trans_le le_top).ne).mp hd) (Real.sqrt_pos.mpr hq))⟩

theorem upper_distance (hχ : χ ∈ maximalAtlas I ∞ M) (hq : 0 < Q) (hc : Comparison g χ Q)
    {R : ℝ} (hi : ball 0 R ⊆ χ.target) (hx : q ∈ χ.source) (hy : z ∈ χ.source)
    (hx' : χ q ∈ ball 0 R) (hy' : χ z ∈ ball 0 R) :
    hg.edist q z ≤ ENNReal.ofReal (Real.sqrt Q * ‖χ z - χ q‖) := by
  have he := lifted_segment hg hχ hq.le (fun y hy v => (hc y hy v).2)
    (χ q) (χ z - χ q) (fun t ht =>
      hi ((convex_ball (0:X) R).add_smul_sub_mem hx' hy' ht))
  rwa [add_sub_cancel,χ.left_inv hx,χ.left_inv hy] at he

theorem chart_distance [T2Space M] (hχ : χ ∈ maximalAtlas I ∞ M) (hq : 0 < Q)
    (hr : 0 < r) (hc : Comparison g χ Q) (hs : χ.source = hg.spatialBall p r) (hp : χ p = 0)
    (hi : ball 0 (r / Real.sqrt Q) ⊆ χ.target) (hx : q ∈ χ.source) (hy : z ∈ χ.source)
    (hx' : χ q ∈ ball 0 (r / (4 * Real.sqrt Q))) (hy' : χ z ∈ ball 0 (r / (4 * Real.sqrt Q))) :
    ENNReal.ofReal (‖χ q - χ z‖ / Real.sqrt Q) ≤ hg.edist q z ∧
    hg.edist q z ≤ ENNReal.ofReal (Real.sqrt Q * ‖χ q - χ z‖) := by
  have hh := Real.sqrt_pos.mpr hq
  have hi' : ball 0 (r / (4 * Real.sqrt Q)) ⊆ χ.target :=
    (ball_subset_ball (div_le_div_of_nonneg_left hr.le hh (by linarith))).trans hi
  have h₀ : p ∈ χ.source := by
    letI := hg.emetric
    rw [hs]
    change EDist.edist p p < ENNReal.ofReal r
    rw [edist_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hp' : χ p ∈ ball 0 (r / (4 * Real.sqrt Q)) := by
    rw [hp]
    exact mem_ball_self (by positivity)
  have he₁ := upper_distance hg hχ hq hc hi' h₀ hx hp' hx'
  have he₂ := upper_distance hg hχ hq hc hi' hx hy hx' hy'
  rw [hp,sub_zero] at he₁
  rw [mem_ball,dist_zero_right,lt_div_iff₀ (by positivity)] at hx' hy'
  have ha : hg.edist p q ≤ ENNReal.ofReal (r/4) :=
    he₁.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hb : hg.edist q z < ENNReal.ofReal (r/2) := by
    refine he₂.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr ?_)
    have := mul_le_mul_of_nonneg_left (norm_sub_le (χ z) (χ q)) hh.le
    linarith
  have hm : hg.edist p q + ENNReal.ofReal (r/2) ≤ ENNReal.ofReal r := by
    refine (add_le_add_left ha _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [norm_sub_rev]
  exact ⟨lower_distance hg hχ hq hc hs hm hb,he₂⟩

end Curvature.Harmonic
