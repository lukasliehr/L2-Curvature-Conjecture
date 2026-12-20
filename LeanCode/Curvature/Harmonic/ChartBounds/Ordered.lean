import Curvature.Harmonic.ChartBounds.Coordinates
import Curvature.Harmonic.Interpolation
import Curvature.Harmonic.FixedChart.Ordered

/-!
# Uniform local H² estimates in a harmonic chart

`st:fd019-2:chart-bounds`. In the chart norm the tensor slots are
summed first, while in the weak jet the two differentiation slots come
first. We keep all ordered pairs in both sums.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic

open Atlas Sobolev Extension.Ball.Density
open RicciCoordinates (Mat part part_coord)
open Sobolev.Ball (region)

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {p : M} {χ : OpenPartialHomeomorph M X} {Λ ε R t r : ℝ}

theorem norm_metricMatrix_le (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hΛ : 1 ≤ Λ) (hc : Comparison g χ Λ) {y : X} (hy : y ∈ χ.target) :
    ‖metricMatrix χ g y‖ ≤ √3 * Λ := by
  obtain ⟨e, l, he, _, _, hb⟩ :=
    LimitBackground.symmetric_spectrum ((coordinate_metric hg hχ).symm hy)
  have hl := hb Λ⁻¹ Λ (fun v => by rw [metric_quadratic]; exact hc _ hy v)
  have hΛ' := zero_lt_one.trans_le hΛ
  apply le_of_sq_le_sq _ (by positivity)
  rw [matrix_basis_sum _ e, mul_pow, Real.sq_sqrt (by norm_num)]
  calc
    _ ≤ ∑ _ : Fin 3, Λ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      have h : euclideanOperator (metricMatrix χ g y) (e i) = l i • e i := by
        rw [euclideanOperator_apply, he]
        rfl
      rw [h, norm_smul, e.orthonormal.1 i, mul_one, Real.norm_of_nonneg
        ((inv_pos.mpr hΛ').le.trans (hl i).1)]
      exact (hl i).2
    _ = _ := by simp

private theorem directional_entry {U : Set X} (ho : IsOpen U) {G : X → Mat 3}
    (hs : ContDiffOn ℝ 2 G U) {y : X} (hy : y ∈ U) (i j a b : Fin 3) :
    directional [axis a, axis b] (fun z => G z i j) y = D₂ G y a b i j := by
  have he : part b (fun z => G z i j) =ᶠ[𝓝 y] fun z => part b G z i j := by
    filter_upwards [ho.mem_nhds hy] with z hz
    exact part_coord ((hs.contDiffAt (ho.mem_nhds hz)).differentiableAt (by norm_num)) b i j
  have hd : DifferentiableAt ℝ (part b G) y :=
    (((hs.fderiv_of_isOpen ho (by norm_num : (1:ℕ∞ω) + 1 ≤ 2)).clm_apply
      (contDiffOn_const (c := RicciCoordinates.axis b))).contDiffAt
        (ho.mem_nhds hy)).differentiableAt one_ne_zero
  have h := (GeometryBackground.mixed_second (hs.contDiffAt (ho.mem_nhds hy)) (axis a) (axis b)).1
  change fderiv ℝ (part b (fun z => G z i j)) y (axis a) = _
  rw [he.fderiv_eq]
  exact (part_coord hd a i j).trans (congrArg (fun A : Mat 3 => A i j) h)

theorem norm_D₂_metricMatrix (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    {y : X} (hy : y ∈ χ.target) :
    ‖D₂ (metricMatrix χ g) y‖ = hessianSize χ g y := by
  rw [← Real.sqrt_sq (norm_nonneg _), hessianSize, PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.norm_sq_eq_of_L2, frobenius_norm_sq,
    directional_entry χ.open_target (metricMatrix_two hg hχ).regular hy]
  congr 1
  let W := fun (ab ij : Fin 3 × Fin 3) => (D₂ (metricMatrix χ g) y ab.1 ab.2 ij.1 ij.2)^2
  simpa only [W, Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := W))

theorem IsHarmonicChart.exp_comparison {hg : IsRiemannian I g}
    (h : IsHarmonicChart hg p r ε χ) : Comparison g χ (Real.exp ε) := by
  intro y hy v
  simpa only [Real.exp_neg] using h.comparison y hy v

theorem IsHarmonicChart.hessian_bound {hg : IsRiemannian I g}
    (h : IsHarmonicChart hg p r ε χ) (hi : ball 0 R ⊆ χ.target) :
    eLpNorm (D₂ (metricMatrix χ g)) 2 (volume.restrict (ball 0 R)) ≤
      ENNReal.ofReal (ε / √r) := by
  have he : eLpNorm (D₂ (metricMatrix χ g)) 2 (volume.restrict χ.target) =
      hessianNorm χ g := by
    refine eLpNorm_congr_norm_ae ?_
    filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with y hy
    rw [norm_D₂_metricMatrix hg h.atlas hy, hessianSize, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hp := Real.sqrt_pos.mpr h.positive
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hi)).trans ?_
  rw [he, ENNReal.ofReal_div_of_pos hp, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hp).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h.bound

private theorem memLp_two_of_bound {V : Type*} [NormedAddCommGroup V] {F : X → V}
    (hc : ContinuousOn F (ball 0 R)) (hb : eLpNorm F 2 (volume.restrict (ball 0 R)) < ⊤) :
    MemLp F 2 (volume.restrict (ball 0 R)) :=
  ⟨hc.aestronglyMeasurable measurableSet_ball, hb⟩

/-- The constant uses only the inner radius and the common chart parameters. -/
theorem IsHarmonicChart.ordered_bound {hg : IsRiemannian I g}
    (h : IsHarmonicChart hg p r ε χ) (hi : ball 0 R ⊆ χ.target) (ht : 0 < t) (htR : t < R) :
    let G := metricMatrix χ g
    OrderedData (region 0 t) 2 2 G (D₁ G) (D₂ G) ∧
      orderedSize (region 0 t) 2 2 G (D₁ G) (D₂ G) ≤
        ENNReal.ofReal (localConstant t * (√3 * Real.exp ε + ε / √r)) := by
  letI := InteriorHessian.frobeniusInner 3
  let G := metricMatrix χ g
  let μ := volume.restrict (ball (0:X) R)
  have hs : ContDiffOn ℝ ∞ G (ball 0 R) := (smooth_metricMatrix hg h.atlas).mono hi
  have hn : ∀ᵐ y ∂μ, ‖G y‖ ≤ √3 * Real.exp ε := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact norm_metricMatrix_le hg h.atlas (Real.one_le_exp h.tolerance.1.le) h.exp_comparison (hi hy)
  have hm : MemLp G ⊤ μ :=
    memLp_top_of_bound (hs.continuousOn.aestronglyMeasurable measurableSet_ball) _ hn
  have hD : ContinuousOn (D₂ G) (ball 0 R) :=
    fun y hy => (continuousAt_D₂ (hs.contDiffAt (isOpen_ball.mem_nhds hy))).continuousWithinAt
  have hd : MemLp (D₂ G) 2 μ :=
    memLp_two_of_bound hD ((h.hessian_bound hi).trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨hw,hb⟩ := local_interpolation ht htR hs hm hd (FixedChart.weak_hessian hs)
  have h₀ := localConstant_pos ht
  have hε := h.tolerance.1
  refine ⟨hw, (ENNReal.le_ofReal_iff_toReal_le hw.finite.ne (by positivity)).mpr
    (hb.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) h₀.le))⟩
  · rw [eLpNorm_exponent_top]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (eLpNormEssSup_le_of_ae_bound hn)
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h.hessian_bound hi)

end Curvature.Harmonic
