import Curvature.Geometry.ExitLength
import Curvature.Calculus.MetricDensity
import Curvature.Harmonic.Volume

/-!
# Volume comparison in a centered chart

For `st:fm181-3:ball-volume`, use the strict distance inequality to
exclude exit even at the largest comparison radius. Only the image
of the intrinsic ball is integrated, so the two quadratic bounds are
needed only on the indicated open coordinate ball.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.IsRiemannian
open Atlas
open Harmonic (X volumeMeasure metricMatrix)

local notation "I" => 𝓘(ℝ,X)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold I ∞ S]
    [T2Space S] {g : BilinearField I S} {p : S} {χ : OpenPartialHomeomorph S X}
    {d m M b : ℝ} (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ S)
    (hp : p ∈ χ.source) (hz : χ p = 0) (hd : 0 < d) (ht : closedBall (0:X) d ⊆ χ.target)
    (hm : 0 < m) (hmM : m ≤ M)
    (hc : ∀ y ∈ ball (0:X) d, ∀ v, m^2 * ‖v‖^2 ≤ coefficients χ g y v v ∧
      coefficients χ g y v v ≤ M^2 * ‖v‖^2)

include hχ hp hz hd ht hm hmM hc

theorem centered_ball_image (_hb : 0 < b) (hb' : b ≤ m*d) :
    hg.spatialBall p b ⊆ χ.source ∧ ball 0 (b/M) ⊆ χ '' hg.spatialBall p b ∧
    χ '' hg.spatialBall p b ⊆ ball 0 (b/m) := by
  have hout (q) (hq : q ∈ hg.spatialBall p b) : q ∈ χ.source ∧ ‖χ q‖ < b/m := by
    obtain ⟨P,hP⟩ := hg.exists_admissible_lt hq
    have hl := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hg.length_nonneg P)).mp hP
    have H := hg.exit_length hχ hm ht (fun y hy v => (hc y hy v).1) hp
      (by rwa [hz,norm_zero]) P
    have hs : MapsTo P.curve (Icc 0 1) (χ.source ∩ χ ⁻¹' ball 0 d) := by
      by_contra hn
      have hh := H.1 hn
      rw [hz,norm_zero,sub_zero] at hh
      exact hl.not_ge (hb'.trans hh)
    have hq' := (hs (right_mem_Icc.mpr zero_le_one)).1
    rw [P.finish] at hq'
    have hle := H.2 hs
    rw [hz,sub_zero,inv_mul_eq_div] at hle
    exact ⟨hq',hle.trans_lt (div_lt_div_of_pos_right hl hm)⟩
  refine ⟨fun q hq => (hout q hq).1,?_,?_⟩
  · intro y hy
    let ψ := (χ.symm.restrOpen (ball 0 d) Metric.isOpen_ball).symm
    have ha : ψ ∈ maximalAtlas I ∞ S := by
      apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
      exact ⟨(contMDiffOn_of_mem_maximalAtlas hχ).mono fun _ h => h.1,
        (contMDiffOn_symm_of_mem_maximalAtlas hχ).mono fun _ h => h.1⟩
    have hM := hm.trans_le hmM
    have hsub : ball (0:X) d ⊆ χ.target := ball_subset_closedBall.trans ht
    have he : ψ.target = ball 0 d := inter_eq_right.mpr hsub
    have hy' : y ∈ ball (0:X) d := ball_subset_ball ((div_le_iff₀ hM).mpr
      (hb'.trans (by rw [mul_comm d]; exact mul_le_mul_of_nonneg_right hmM hd.le))) hy
    have hh := Harmonic.lifted_segment hg ha (sq_nonneg M)
      (fun z hz v => (hc z hz.2 v).2) 0 y (fun t ht => by
        rw [he,zero_add]
        simpa using (convex_ball (0:X) d).add_smul_sub_mem (mem_ball_self hd) hy' ht)
    change hg.edist (χ.symm 0) (χ.symm (0+y)) ≤ _ at hh
    have hi : χ.symm 0 = p := by rw [← hz,χ.left_inv hp]
    rw [hi,zero_add,Real.sqrt_sq hM.le] at hh
    refine ⟨χ.symm y,hh.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr ?_),
      χ.right_inv (hsub hy')⟩
    rw [mul_comm]
    exact (lt_div_iff₀ hM).mp (mem_ball_zero_iff.mp hy)
  · rintro y ⟨q,hq,rfl⟩
    exact mem_ball_zero_iff.mpr (hout q hq).2

omit hχ hp hz hd ht hmM hc [T2Space S] in
private theorem ball_factor (hM : 0 < M) (hb : 0 < b) :
    ENNReal.ofReal (m^3) * volume (ball (0:X) (b/M)) =
      ENNReal.ofReal ((m/M)^3 * (4*π/3) * b^3) := by
  rw [EuclideanSpace.volume_ball_fin_three,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  exact congrArg ENNReal.ofReal (by ring)

variable [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]

theorem centered_ball_volume (hb : 0 < b) (hb' : b ≤ m*d) :
    ENNReal.ofReal ((m/M)^3 * (4*π/3) * b^3) ≤ volumeMeasure hg (hg.spatialBall p b) ∧
    volumeMeasure hg (hg.spatialBall p b) ≤ ENNReal.ofReal ((M/m)^3 * (4*π/3) * b^3) ∧
    volumeMeasure hg (hg.spatialBall p b) < ⊤ := by
  obtain ⟨hs,hi,ho⟩ := hg.centered_ball_image hχ hp hz hd ht hm hmM hc hb hb'
  have hu := χ.isOpen_image_of_subset_source (hg.isOpen_spatialBall p b) hs
  have hD (y) (hy : y ∈ χ '' hg.spatialBall p b) :
      m^3 ≤ √(metricMatrix χ g y).det ∧ √(metricMatrix χ g y).det ≤ M^3 := by
    have hv : y ∈ ball (0:X) d := ball_subset_ball
      ((div_le_iff₀ hm).mpr (by rwa [mul_comm d])) (ho hy)
    exact (metric_density hg hχ (ht (ball_subset_closedBall hv)) hm hmM (hc _ hv)).1
  have hM := hm.trans_le hmM
  rw [Harmonic.volume_chart_sqrt_det hg hχ (hg.measurableSet_spatialBall _ _) hs]
  have h₁ := setLIntegral_mono' (μ := volume) hu.measurableSet
    (fun y hy => ENNReal.ofReal_le_ofReal (hD y hy).1)
  have h₂ := setLIntegral_mono' (μ := volume) hu.measurableSet
    (fun y hy => ENNReal.ofReal_le_ofReal (hD y hy).2)
  rw [setLIntegral_const] at h₁ h₂
  have hlow := (mul_le_mul_right (measure_mono hi) _).trans h₁
  have hupp := h₂.trans (mul_le_mul_right (measure_mono ho) _)
  rw [ball_factor hm hM hb] at hlow
  rw [ball_factor hM hm hb] at hupp
  exact ⟨hlow,hupp,hupp.trans_lt ENNReal.ofReal_lt_top⟩

theorem centered_unit_lower (hb : 0 < b) (hb' : b ≤ 1) :
    ENNReal.ofReal ((m/M)^3 * (4*π/3) * min 1 (m*d) ^ 3 * b^3) ≤
      volumeMeasure hg (hg.spatialBall p b) := by
  have ha : 0 < min 1 (m*d) := by positivity
  have hh := (hg.centered_ball_volume hχ hp hz hd ht hm hmM hc (mul_pos hb ha)
    ((mul_le_of_le_one_left ha.le hb').trans (min_le_right _ _))).1
  rw [mul_pow,mul_comm (b^3),← mul_assoc] at hh
  exact hh.trans (measure_mono fun _ hx => lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right hb.le (min_le_left _ _))))

end Curvature.IsRiemannian
