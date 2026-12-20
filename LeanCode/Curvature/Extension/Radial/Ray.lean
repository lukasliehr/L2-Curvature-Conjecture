import Curvature.Extension.Radial.WeakAdjoint
import Curvature.Extension.Radial.Line
import Curvature.Measure.ParameterDerivatives
import Curvature.Measure.Mollifier.Weak

/-!
# Smooth kernels from compact profiles on a cone

The integral of a scalar component is enough for all entries of the two operators.
Its weight is `t^m` with integer `m = d - 4`. Derivatives are taken on annuli,
so the integration variable stays on a compact subinterval of the positive ray.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Distributions

noncomputable section

namespace Curvature.Extension.Radial

open Sobolev Mixed

def ray (m : ℤ) (B : X → ℝ) (x : X) : ℝ := ∫ t in Ioi (0 : ℝ), t ^ m * B (t⁻¹ • x)

theorem ray_homogeneous (m : ℤ) (B : X → ℝ) : Homogeneous (m + 1) (ray m B) := by
  intro r hr x _
  have H := integral_comp_mul_left_Ioi (fun t => t ^ m * B (t⁻¹ • r • x)) 0 hr
  rw [mul_zero, smul_eq_mul] at H
  have he (t : ℝ) : (r * t) ^ m * B ((r * t)⁻¹ • r • x) = r ^ m * (t ^ m * B (t⁻¹ • x)) := by
    rw [mul_zpow, mul_inv_rev, mul_smul, inv_smul_smul₀ hr.ne', mul_assoc]
  simp_rw [he] at H
  rw [integral_const_mul] at H
  rw [ray, ray, smul_eq_mul, zpow_add₀ hr.ne', zpow_one, mul_comm _ r, mul_assoc]
  rw [H, mul_inv_cancel_left₀ hr.ne']

theorem ray_support {d : Dir} {B : X → ℝ}
    (hs : tsupport B ⊆ closedBall (axis d) (1 / 8)) (m : ℤ) {x : X} (hx : x ∉ cone d) :
    ray m B x = 0 := by
  unfold ray
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  have h : 0 < t := ht
  have hv : t⁻¹ • x ∉ tsupport B := by
    intro hy
    exact hx ⟨t, t⁻¹ • x, h, mem_closedBall_iff_norm.mp (hs hy), (smul_inv_smul₀ h.ne' x).symm⟩
  rw [image_eq_zero_of_notMem_tsupport hv, mul_zero]

theorem ray_zero {d : Dir} {B : X → ℝ}
    (hs : tsupport B ⊆ closedBall (axis d) (1 / 8)) (m : ℤ) : ray m B 0 = 0 := by
  apply ray_support hs
  rintro ⟨t, z, ht, hz, he⟩
  have hp := (norm_bounds hz).1
  have h := (smul_eq_zero.mp he.symm).resolve_left ht.ne'
  rw [h, norm_zero] at hp
  norm_num at hp

theorem ray_window {d : Dir} {B : X → ℝ}
    (hs : tsupport B ⊆ closedBall (axis d) (1 / 8)) (m : ℤ)
    {r R : ℝ} (hr : 0 < r) {x : X} (hx : r < ‖x‖) (hx' : ‖x‖ < R) :
    ray m B x = ∫ t in Icc (8*r/9) (8*R/7), t ^ m * B (t⁻¹ • x) := by
  let L := Icc (8*r/9) (8*R/7)
  have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) (ht' : t ∉ L) :
      t ^ m * B (t⁻¹ • x) = 0 := by
    have h : 0 < t := ht
    have hv : t⁻¹ • x ∉ tsupport B := by
      intro hy
      obtain ⟨ha, hb⟩ := norm_bounds (mem_closedBall_iff_norm.mp (hs hy))
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le), le_inv_mul_iff₀ h] at ha
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le), inv_mul_le_iff₀ h] at hb
      exact ht' ⟨by linarith, by linarith⟩
    rw [image_eq_zero_of_notMem_tsupport hv, mul_zero]
  let f := fun t : ℝ => t ^ m * B (t⁻¹ • x)
  have hL : L ⊆ Ioi (0 : ℝ) := fun _ h => lt_of_lt_of_le (by positivity) h.1
  change (∫ t in Ioi (0 : ℝ), f t) = ∫ t in L, f t
  have H := integral_indicator (f := f) (μ := volume.restrict (Ioi (0 : ℝ)))
    (show MeasurableSet L from measurableSet_Icc)
  rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hL] at H
  rw [← H]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  by_cases h : t ∈ L
  · exact (indicator_of_mem h f).symm
  rw [indicator_of_notMem h]
  exact he t ht h

private theorem directional_bounded {B : X → ℝ} (hB : ContDiff ℝ ∞ B)
    (hk : HasCompactSupport B) (v : List X) :
    ∃ C : ℝ, ∀ x, ‖directional v B x‖ ≤ C := by
  let φ : 𝓓((⊤ : Weighted.Region), ℝ) := ⟨B, hB, hk, subset_univ _⟩
  have h : directional v B = testD v φ := directional_testD φ v
  rw [h]
  exact (testD v φ).hasCompactSupport.exists_bound_of_continuous (testD v φ).continuous

private def scaledEntry (m : ℤ) (B : X → ℝ) (α : MultiIndex 3) (x : X) (t : ℝ) : ℝ :=
  (t ^ m * t⁻¹ ^ (∑ i, α i)) * directional (coordinateDirections α) B (t⁻¹ • x)

private theorem scaledEntry_deriv (m : ℤ) {B : X → ℝ} (hB : ContDiff ℝ ∞ B)
    (α : MultiIndex 3) (i : Spatial) (x : X) (t : ℝ) :
    fderiv ℝ (fun z => scaledEntry m B α z t) x (Sobolev.axis i) =
      scaledEntry m B (α + unitIndex i) x t := by
  have hperm : (coordinateDirections (α + unitIndex i)).Perm (Sobolev.axis i :: coordinateDirections α) := by
    simpa only [word, Sobolev.axis, List.map_flatMap, List.map_replicate, List.map_cons,
      coordinateDirections] using (word_add_perm α i).map Sobolev.axis
  let n := (coordinateDirections (α + unitIndex i)).length
  have he := directional_perm isOpen_univ ((contDiff_infty.mp hB n).contDiffOn)
    (le_refl n) hperm (mem_univ (t⁻¹ • x))
  have hd := (((directional_contDiff hB (coordinateDirections α)).differentiable (by simp)
    (t⁻¹ • x)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t⁻¹)).const_mul
      (t ^ m * t⁻¹ ^ (∑ i, α i))
  have hsum : (∑ j, (α + unitIndex i) j) = (∑ j, α j) + 1 := by
    simp [Pi.add_apply, Finset.sum_add_distrib, unitIndex, Pi.single_apply]
  unfold scaledEntry
  rw [he, hsum, pow_succ]
  change fderiv ℝ (fun z => _ * ((directional (coordinateDirections α) B) ∘
    (t⁻¹ • ·)) z) x (Sobolev.axis i) = _
  rw [hd.fderiv]
  simp [directional, mul_assoc]

/-- For a fixed finite window bounded away from zero the scaled integral is
smooth on the entire model space. -/
theorem ray_compact_smooth (m : ℤ) {B : X → ℝ} (hB : ContDiff ℝ ∞ B)
    (hk : HasCompactSupport B) {a b : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (fun x : X => ∫ t in Icc a b, t ^ m * B (t⁻¹ • x)) := by
  let G := scaledEntry m B
  choose C hC using fun α : MultiIndex 3 => directional_bounded hB hk (coordinateDirections α)
  let g (α : MultiIndex 3) (t : ℝ) := ‖t ^ m * t⁻¹ ^ (∑ i, α i)‖ * C α
  have hh (α : MultiIndex 3) (t : ℝ) : ContDiff ℝ ∞ (fun x => G α x t) :=
    contDiff_const.mul ((directional_contDiff hB _).comp (by fun_prop))
  have hm (α : MultiIndex 3) (x : X) : StronglyMeasurable (G α x) := by
    have hc := (directional_contDiff hB (coordinateDirections α)).continuous.measurable
    unfold G scaledEntry
    apply Measurable.stronglyMeasurable
    exact (show Measurable (fun t : ℝ => t ^ m * t⁻¹ ^ (∑ i, α i)) by fun_prop).mul
      (hc.comp (measurable_id.inv.smul measurable_const))
  have hi (α : MultiIndex 3) : IntegrableOn (g α) (Icc a b) := by
    have h₀ : ∀ t ∈ Icc a b, t ≠ 0 := fun t ht => (ha.trans_le ht.1).ne'
    apply ContinuousOn.integrableOn_Icc
    exact (((continuousOn_id.zpow₀ m (fun t ht => Or.inl (h₀ t ht))).mul
      ((continuousOn_id.inv₀ h₀).pow _)).norm.mul continuousOn_const)
  have he (α : MultiIndex 3) (x : X) (t : ℝ) : ‖G α x t‖ ≤ g α t := by
    unfold G scaledEntry g
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC α _) (norm_nonneg _)
  apply contDiff_infty.mpr
  intro k
  have H := Fourier.parameter_derivatives
    (ν := volume.restrict (Icc a b)) (d := 3) (k := k) isOpen_univ G g
    (fun α _ t => (hh α t).continuous.continuousOn) (fun α _ x _ => hm α x)
    (fun α _ t => ((hh α t).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn)
    (fun α _ i x _ t => scaledEntry_deriv m hB α i x t) (fun α _ => hi α)
    (fun α _ x _ t => he α x t)
  have h := H.2.1
  simp only [G, scaledEntry, coordinateDirections_zero, directional, Pi.zero_apply,
    Finset.sum_const_zero, pow_zero, mul_one] at h
  exact contDiffOn_univ.mp h

theorem ray_smooth {d : Dir} {B : X → ℝ} (hs : tsupport B ⊆ closedBall (axis d) (1 / 8))
    (hB : ContDiff ℝ ∞ B) (m : ℤ) (x : X) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (ray m B) x := by
  let r := ‖x‖ / 2
  let R := ‖x‖ + 1
  have hpos := norm_pos_iff.mpr hx
  have hr : 0 < r := half_pos hpos
  have hm : ‖x‖ ∈ Ioo r R := ⟨half_lt_self hpos, lt_add_one _⟩
  have hk : HasCompactSupport B :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  apply (ray_compact_smooth m hB hk (b := 8*R/7) (show 0 < 8*r/9 by positivity)).contDiffAt.congr_of_eventuallyEq
  filter_upwards [(isOpen_Ioo.preimage continuous_norm).mem_nhds hm] with y hy
  exact ray_window hs m hr hy.1 hy.2

theorem ray_derivative_bound {d : Dir} {B : X → ℝ} (hs : tsupport B ⊆ closedBall (axis d) (1 / 8))
    (hB : ContDiff ℝ ∞ B) (m : ℤ) (l : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : X, x ≠ 0 →
      ‖iteratedFDeriv ℝ l (ray m B) x‖ ≤ C * ‖x‖ ^ (m + 1 - l) :=
  (ray_homogeneous m B).derivative_bound (ray_smooth hs hB m) l

end Curvature.Extension.Radial
