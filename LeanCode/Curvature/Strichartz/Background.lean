import Curvature.Strichartz.Maximal.Radial
import Curvature.Analysis.PositivePowers
import Curvature.Sobolev.Fourier
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Background for fractional integration and interpolation

Part 6, `st:xb-033:exp-power` and `st:strichartz-abs-a:background`.
Use the radial formulas of `Maximal.Radial`, the positive-ray formulas
of `PositivePowers`, and the integration rules of the Fourier background.
The inner product convention here reverses the slots in mathlib.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace Interval
noncomputable section

namespace Curvature.Strichartz

open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open Sobolev (pairing)

/-- The positive-base power used in the two simple analytic families. -/
theorem exp_power {c : ℝ} (hc : 0 < c) (z : ℂ) :
    ‖Complex.exp (z * Real.log c)‖ = c ^ z.re := by
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,mul_comm,Real.rpow_def_of_pos hc]

theorem three_lines {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : ℂ → V} {z : ℂ} {l u a b : ℝ}
    (hlu : l < u) (hz : z ∈ verticalClosedStrip l u)
    (hd : DiffContOnCl ℂ F (verticalStrip l u))
    (hB : BddAbove ((norm ∘ F) '' verticalClosedStrip l u))
    (ha : ∀ w : ℂ, w.re = l → ‖F w‖ ≤ a) (hb : ∀ w : ℂ, w.re = u → ‖F w‖ ≤ b) :
    let θ := (z.re-l)/(u-l)
    ‖F z‖ ≤ a ^ (1-θ) * b ^ θ :=
  Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hlu hz hd hB ha hb

theorem exponential : Differentiable ℂ Complex.exp ∧
    (∀ z : ℂ, ‖Complex.exp z‖ = Real.exp z.re) ∧
    ∀ c : ℝ, 0 < c → ∀ z : ℂ, ‖Complex.exp (z * Real.log c)‖ = c ^ z.re :=
  ⟨Complex.differentiable_exp,Complex.norm_exp,fun _ => exp_power⟩

theorem power_interval {a b r : ℝ} (h : -1 < r ∨ r ≠ -1 ∧ (0 : ℝ) ∉ [[a,b]]) :
    (∫ x in a..b, x ^ r) = (b ^ (r+1) - a ^ (r+1))/(r+1) :=
  integral_rpow h

theorem power_rays {R a : ℝ} (hR : 0 < R) :
    (-1 < a → (∫⁻ t in Ioo 0 R, ENNReal.ofReal (t ^ a)) =
      ENNReal.ofReal (R ^ (a+1) / (a+1))) ∧
    (a < -1 → (∫⁻ t in Ioi R, ENNReal.ofReal (t ^ a)) =
      ENNReal.ofReal (R ^ (a+1) / (-a-1))) :=
  ⟨fun h => (PositivePowers.bounded hR h).2.2,fun h => (PositivePowers.tail hR h).2.2⟩

section Measures

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

theorem increasing_union (μ : Measure X) {s : ℕ → Set X} (hs : Monotone s) :
    μ (⋃ n, s n) = ⨆ n, μ (s n) ∧ Tendsto (μ ∘ s) atTop (𝓝 (μ (⋃ n, s n))) :=
  ⟨hs.measure_iUnion,tendsto_measure_iUnion_atTop hs⟩

theorem series {ι : Type*} [Countable ι] {f : ι → X → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) μ) :
    (∫⁻ x, ∑' i, f i x ∂μ) = ∑' i, ∫⁻ x, f i x ∂μ :=
  lintegral_tsum hf

theorem sections {G : X × Y → ℝ≥0∞} (hG : Measurable G) :
    (∀ μ : Measure X, SFinite μ → Measurable (fun y => ∫⁻ x, G (x,y) ∂μ)) ∧
    (∀ ν : Measure Y, SFinite ν → Measurable (fun x => ∫⁻ y, G (x,y) ∂ν)) :=
  ⟨fun _ _ => hG.lintegral_prod_left',fun _ _ => hG.lintegral_prod_right'⟩

theorem density (μ : Measure X) {w g : X → ℝ≥0∞} (hw : Measurable w) (hg : Measurable g) :
    (∫⁻ x, g x ∂μ.withDensity w) = ∫⁻ x, w x * g x ∂μ :=
  lintegral_withDensity_eq_lintegral_mul _ hw hg

end Measures

section Hilbert

variable {𝕜 H K X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    [MeasurableSpace X] {μ : Measure X}

theorem L2_pairing (𝕜 : Type*) [RCLike 𝕜] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (f g : Lp V 2 μ) :
    CompleteSpace (Lp V 2 μ) ∧ Integrable (fun x => pairing 𝕜 (f x) (g x)) μ ∧
      pairing 𝕜 f g = ∫ x, pairing 𝕜 (f x) (g x) ∂μ :=
  ⟨inferInstance,L2.integrable_inner g f,L2.inner_def g f⟩

theorem riesz (φ : H →L[𝕜] 𝕜) :
    ∃! w : H, ‖w‖ = ‖φ‖ ∧ ∀ v, φ v = pairing 𝕜 v w := by
  let R := InnerProductSpace.toDual 𝕜 H
  refine ⟨R.symm φ,⟨R.symm.norm_map _,fun v => ?_⟩,fun w hw => ?_⟩
  · exact (DFunLike.congr_fun (R.apply_symm_apply φ) v).symm
  apply R.injective
  rw [R.apply_symm_apply]
  exact ContinuousLinearMap.ext fun v => (hw.2 v).symm

theorem adjoint (T : H →L[𝕜] K) :
    ‖ContinuousLinearMap.adjoint T‖ = ‖T‖ ∧
    ∀ h k, pairing 𝕜 (T h) k = pairing 𝕜 h (ContinuousLinearMap.adjoint T k) :=
  ⟨ContinuousLinearMap.adjoint.norm_map T,
    fun h k => (ContinuousLinearMap.adjoint_inner_left T h k).symm⟩

end Hilbert
end Curvature.Strichartz
