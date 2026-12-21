import Curvature.Harmonic.Buffered.Metric
import Curvature.Measure.Holder

/-!
# The derivative bound for the second tensor

For `st:fd036-1:buffered-chart-bounds` apply Hölder on the smaller
ball, with exponent four on both inputs. A common numerical factor
eight absorbs the density loss and both Christoffel corrections.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Buffered

open RicciCoordinates (Mat Γ)
open Sobolev (axis Gradient)
open Extension.Ball.Density (D₁ D₂)
open DivCurl (arrayNorm arrayNorm_contract)

open Atlas (coefficients coordinateBasis)
local notation "I" => 𝓘(ℝ, X)
local notation "b₀" => Initial.basis
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g k : BilinearField I M} {p : M} {χ : OpenPartialHomeomorph M X} {ε r : ℝ}
    {hg : IsRiemannian I g} (hχ : χ ∈ maximalAtlas I ∞ M)
    (hk : Atlas.SmoothEntries b₀ k) {y : X}

include hχ hk in
theorem entries_continuous (hg : IsRiemannian I g) :
    ContinuousOn (fun x => ‖entries χ (nabla hg k) x‖) χ.target := by
  let F := entries χ (nabla hg k)
  have hc (i j l : Fin 3) : ContinuousOn (fun x => F x i j l) χ.target := by
    have H := Tensor.smooth_covariantDerivative hg.toSmoothMetric isOpen_univ
      ((Tensor.regularOn_ofFormField_iff b₀).mpr hk) χ hχ Fin.elim0 ![i,j,l]
    rw [preimage_univ,inter_univ] at H
    exact H.continuousOn
  have he (x : X) : ‖F x‖ = √(∑ i, ∑ j, ∑ l, F x i j l ^ 2) := by
    rw [← array_sq,Real.sqrt_sq (norm_nonneg _)]
  exact (continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_finsetSum Finset.univ fun j _ =>
      continuousOn_finsetSum Finset.univ fun l _ => (hc i j l).pow 2).sqrt.congr fun x _ => he x

theorem norm_constants : (2:ℝ)^(11/8:ℝ) ≤ 4 ∧ (2:ℝ)^(9/4:ℝ) ≤ 8 := by
  constructor
  · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (11/8:ℝ) ≤ 2)).trans_eq (by norm_num)
  · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (9/4:ℝ) ≤ 3)).trans_eq (by norm_num)

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (h : IsHarmonicChart hg p r ε χ) (hK : IsCompact (Harmonic.closedBall hg p r)) {P : ℝ}
    (hP : 0 ≤ P)
    (h₀ : eLpNorm (fun z => hg.tensorNorm (Tensor.ofFormField k z)) 4 (volumeMeasure hg) ≤
      ENNReal.ofReal (√P))
    (h₁ : eLpNorm (fun z => hg.tensorNorm (nabla hg k z)) 2 (volumeMeasure hg) ≤ ENNReal.ofReal P)

local notation "μ" => volume.restrict (ball (0:X) (r/4))

include h hK

include h₀ in
theorem tensor_four : eLpNorm (metricMatrix χ k) 4 μ ≤ ENNReal.ofReal (K₀ P) := by
  refine (form_size h.atlas hg (comparison h hK) measurableSet_ball (quarter_ball h hK) k).trans ?_
  rw [K₀,ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal norm_constants.1) h₀

include h₁ in
theorem tensor_two : eLpNorm (entries χ (nabla hg k)) 2 μ ≤ ENNReal.ofReal (8*P) := by
  refine (derivative_size h.atlas hg (comparison h hK) measurableSet_ball
    (quarter_ball h hK) (nabla hg k)).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal norm_constants.2) h₁

include h₀ hk in
theorem product_size :
    let f := fun y => 6 * ‖D₁ (metricMatrix χ g) y‖ * ‖metricMatrix χ k y‖
    AEStronglyMeasurable f μ ∧ eLpNorm f 2 μ ≤ ENNReal.ofReal (6 * F₀ ε r * K₀ P) := by
  intro f
  have hs := quarter_ball h hK
  have hm := ((first_continuous χ.open_target (smooth_metricMatrix hg h.atlas)).mono hs).norm
    |>.aestronglyMeasurable («μ» := volume) measurableSet_ball
  have hn := ((smooth_k h.atlas hk).continuousOn.mono hs).norm.aestronglyMeasurable
    («μ» := volume) measurableSet_ball
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have he : ∀ᵐ y ∂μ, ‖f y‖ ≤ 6 * ‖‖D₁ (metricMatrix χ g) y‖‖ * ‖‖metricMatrix χ k y‖‖ :=
    Eventually.of_forall fun _ => by simp [f,norm_mul]
  have H := eLpNorm_le_mul_of_ae_le_mul (p := 4) (q := 4) (r := 2) hm hn
    (by norm_num : (0:ℝ) ≤ 6) he
  rw [eLpNorm_norm,eLpNorm_norm] at H
  have hr := h.positive
  have ht := h.tolerance.1
  have hb : 0 ≤ F₀ ε r := by
    have := one_le_Ch
    unfold F₀ G₀
    positivity
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 6 * F₀ ε r),ENNReal.ofReal_mul (by norm_num)]
  exact ⟨(hm.const_smul (6:ℝ)).mul hn,H.trans
    (mul_le_mul' (mul_le_mul_right (metric_four h hK) _) (tensor_four h hK h₀))⟩

include hk h₀ h₁ hP in
theorem derivative_two : eLpNorm (D₁ (metricMatrix χ k)) 2 μ ≤ ENNReal.ofReal (D₀ ε r P) := by
  let u := fun y => ‖entries χ (nabla hg k) y‖
  let f := fun y => 6 * ‖D₁ (metricMatrix χ g) y‖ * ‖metricMatrix χ k y‖
  have hs := quarter_ball h hK
  have hm : AEStronglyMeasurable u μ :=
    ((entries_continuous h.atlas hk hg).mono hs).aestronglyMeasurable measurableSet_ball
  have he : ∀ᵐ y ∂μ, ‖D₁ (metricMatrix χ k) y‖ ≤ (u+f) y := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact ordinary_bound h.atlas hk hg (hs hy) (inverse_le (hg := hg) h.atlas (comparison h hK) (hs hy))
  obtain ⟨ha,hb⟩ := product_size hk h hK h₀
  refine (eLpNorm_mono_ae_real he).trans ((eLpNorm_add_le hm ha
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_)
  have hu : eLpNorm u 2 μ ≤ ENNReal.ofReal (8*P) :=
    (eLpNorm_norm _).trans_le (tensor_two h hK h₁)
  apply (add_le_add hu hb).trans
  have hf : 0 ≤ F₀ ε r := by
    have hr := h.positive
    have ht := h.tolerance.1
    have := one_le_Ch
    unfold F₀ G₀
    positivity
  have hk' : 0 ≤ K₀ P := by unfold K₀; positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by unfold D₀; nlinarith)

end Curvature.Harmonic.Buffered
