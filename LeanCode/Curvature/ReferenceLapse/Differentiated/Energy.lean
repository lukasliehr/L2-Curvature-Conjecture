import Curvature.ReferenceLapse.Low.Hessian
import Curvature.ReferenceLapse.Low.Testing

/-!
# The energy bound for the differentiated lapse equation

For `st:reference-lapse:differentiated:estimates`. On a leaf with a comparable global chart the
equation `(-Δ+V)w = div A + s` with `V ≥ 0` is tested with `χw` for the dilated cutoffs of
`Low.Cutoff`. The terms with `dχ` vanish in the limit, so `‖dw‖₂ ≤ ‖A‖₂ + S‖s‖_{6/5}`. No division
by `‖dw‖₂` is made when it is zero.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse
open Harmonic (X laplacian volumeMeasure)
open Green.LogLapse (gradient_pair_le)
open MetricWeights (Comparable)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- Integration of a pointwise bound with two pairs of terms that cancel. -/
theorem integral_test {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {F P P' Q Q' a b c d : Y → ℝ} (hF : Integrable F μ) (hP : Integrable P μ)
    (hP' : Integrable P' μ) (hQ : Integrable Q μ) (hQ' : Integrable Q' μ) (ha : Integrable a μ)
    (hb : Integrable b μ) (hc : Integrable c μ) (hd : Integrable d μ)
    (e : ∫ x, P x ∂μ = -∫ x, P' x ∂μ) (e' : ∫ x, Q x ∂μ = -∫ x, Q' x ∂μ)
    (h : ∀ x, F x ≤ ((P x + P' x) + (Q x + Q' x)) + (a x + b x + c x + d x)) :
    (∫ x, F x ∂μ) ≤ (∫ x, a x ∂μ) + (∫ x, b x ∂μ) + (∫ x, c x ∂μ) + ∫ x, d x ∂μ := by
  refine (integral_mono hF (((hP.add hP').add (hQ.add hQ')).add (((ha.add hb).add hc).add hd))
    h).trans_eq ?_
  rw [integral_add' ((hP.add hP').add (hQ.add hQ')) (((ha.add hb).add hc).add hd),
    integral_add' (hP.add hP') (hQ.add hQ'),integral_add' hP hP',integral_add' hQ hQ',
    integral_add' ((ha.add hb).add hc) hd,integral_add' (ha.add hb) hc,integral_add' ha hb,e,e']
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g} [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {w V s α : M → ℝ} {A : ∀ x : M, TangentSpace I x} {Λ S : ℝ}

local notation "ν" => volumeMeasure hg
local notation "dw" => hg.differentialNorm w

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem gradient_field (hg : IsRiemannian I g) (hw : ContMDiff I ℝ₀ ∞ w) :
    ContMDiff I (I).tangent 1 (T% (gradient I g w)) :=
  contMDiffOn_univ.mp (Harmonic.gradient_regular hg.toSmoothMetric isOpen_univ
    (hw.contMDiffOn.of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)))

/-- The energy bound. The field A enters through its length α. -/
theorem rate_energy (c : Diffeomorph I I M X ∞) (hΛ : 1 ≤ Λ)
    (hc : Comparable (GlobalChart.metric g c) Λ) (hS : 0 ≤ S) (hw : ContMDiff I ℝ₀ ∞ w)
    (mw : MemLp w 6 ν) (md : MemLp dw 2 ν) (hs : N ν 6 w ≤ S * N ν 2 dw)
    (hA : ContMDiff I (I).tangent 1 (T% A)) (hα : ∀ x, 0 ≤ α x)
    (hl : ∀ (f : M → ℝ) x, |mvfderiv I f x (A x)| ≤ hg.differentialNorm f x * α x)
    (mα : MemLp α 2 ν) (ms : MemLp s (6/5) ν) (hV : ∀ x, 0 ≤ V x)
    (he : ∀ x, -laplacian hg w x + V x * w x = hg.divergence A x + s x) :
    N ν 2 dw ≤ N ν 2 α + S * N ν (6/5) s := by
  letI := GlobalChart.hausdorff c
  haveI : IsLocallyFiniteMeasure ν := (hg.toSmoothMetric.volumeMeasure_properties b₃).1
  have cd := hg.continuous_differentialNorm (hw.of_le (by simp))
  have d₀ (x : M) : 0 ≤ dw x := hg.differentialNorm_nonneg w x
  obtain ⟨i₁,l₁⟩ := cutoff_error hg c hΛ hc mw md
  obtain ⟨i₂,l₂⟩ := cutoff_error hg c hΛ hc mw mα
  obtain ⟨i₃,b₃'⟩ := integral_mul_le ENNReal.inv_two_add_inv_two md mα d₀ hα
  have h₆ : ENNReal.HolderConjugate 6 (6/5) :=
    ENNReal.HolderConjugate.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  obtain ⟨i₄,b₄⟩ := integral_mul_le (a := fun x => |w x|) (b := fun x => |s x|)
    h₆.inv_add_inv_eq_one mw.abs ms.abs (fun _ => abs_nonneg _) fun _ => abs_nonneg _
  have hN {p : ℝ≥0∞} (f : M → ℝ) : N ν p (fun x => |f x|) = N ν p f := by
    unfold N
    exact congrArg _ (eLpNorm_norm f)
  have key (m : ℕ) : (∫ x, cutoff c (m+1) x * dw x ^ 2 ∂ν) ≤
      (∫ x, |w x| * hg.differentialNorm (cutoff c (m+1)) x * |dw x| ∂ν) +
        (∫ x, |w x| * hg.differentialNorm (cutoff c (m+1)) x * |α x| ∂ν) +
          (∫ x, dw x * α x ∂ν) + ∫ x, |w x| * |s x| ∂ν := by
    set χ := cutoff c (m+1:ℝ)
    have hρ : (0:ℝ) < m+1 := by positivity
    have hχ : ContMDiff I ℝ₀ ∞ χ := cutoff_smooth c _
    have hχ₀ : ∀ x, χ x ∈ Icc (0:ℝ) 1 := cutoff_range c _
    have hχc : HasCompactSupport χ := cutoff_compact c hρ
    have hφ : ContMDiff I ℝ₀ ∞ (χ*w) := hχ.mul hw
    have hφc : HasCompactSupport (χ*w) := hχc.mul_right
    obtain ⟨j₁,j₂,e₁⟩ := hg.toSmoothMetric.global_parts b₃ (gradient_field hg hw)
      (hφ.of_le (by simp)) (hφc.inter_right isClosed_closure)
    obtain ⟨j₃,j₄,e₂⟩ := hg.toSmoothMetric.global_parts b₃ hA
      (hφ.of_le (by simp)) (hφc.inter_right isClosed_closure)
    have i₀ : Integrable (fun x => χ x * dw x ^ 2) ν :=
      (hχ.continuous.mul (cd.pow 2)).integrable_of_hasCompactSupport hχc.mul_right
    have hd (x : M) (v : TangentSpace I x) :
        mvfderiv I (χ*w) x v = χ x * mvfderiv I w x v + w x * mvfderiv I χ x v := by
      rw [mvfderiv_mul (hχ.mdifferentiable (by simp) x) (hw.mdifferentiable (by simp) x)]
      rfl
    refine integral_test i₀ j₁ j₂ j₃ j₄ (i₁ m) (i₂ m) i₃ i₄ e₁ e₂ fun x => ?_
    have h₁ : mvfderiv I w x (gradient I g w x) = dw x ^ 2 :=
      (hg.toSmoothMetric.gradient_pairing w x _).symm.trans (Green.LogLapse.f_eq hg w x)
    have h₂ := gradient_pair_le hg χ w x
    have h₃ := hl w x
    have h₄ := hl χ x
    have c₀ := (hχ₀ x).1
    have c₁ := (hχ₀ x).2
    have t₁ : -(w x * mvfderiv I χ x (gradient I g w x)) ≤
        |w x| * hg.differentialNorm χ x * |dw x| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul,mul_assoc,abs_of_nonneg (d₀ x)]
      exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
    have t₂ : -(w x * mvfderiv I χ x (A x)) ≤ |w x| * hg.differentialNorm χ x * |α x| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul,mul_assoc,abs_of_nonneg (hα x)]
      exact mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)
    have t₃ : -(χ x * mvfderiv I w x (A x)) ≤ dw x * α x := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul,abs_of_nonneg c₀]
      exact (mul_le_of_le_one_left (abs_nonneg _) c₁).trans h₃
    have t₄ : χ x * (w x * s x) ≤ |w x| * |s x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg c₀]
      exact mul_le_of_le_one_left (by positivity) c₁
    have t₅ : 0 ≤ χ x * (V x * w x ^ 2) := mul_nonneg c₀ (mul_nonneg (hV x) (sq_nonneg _))
    have h₆ : hg.divergence (gradient I g w) x = laplacian hg w x := rfl
    have h₇ : (χ*w) x = χ x * w x := rfl
    rw [hd,hd,h₁,h₆,h₇]
    have h₈ : χ x * w x * laplacian hg w x + χ x * w x * hg.divergence A x =
        χ x * (V x * w x ^ 2) - χ x * (w x * s x) := by
      linear_combination -(χ x * w x) * he x
    linarith only [t₁,t₂,t₃,t₄,t₅,h₈]
  have hsq : Integrable (fun x => dw x ^ 2) ν := md.integrable_sq
  have lim : Tendsto (fun m : ℕ => ∫ x, cutoff c (m+1) x * dw x ^ 2 ∂ν) atTop
      (𝓝 (∫ x, dw x ^ 2 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => dw x ^ 2) (fun m =>
      ((cutoff_smooth c _).continuous.mul (cd.pow 2)).aestronglyMeasurable) hsq
      (fun m => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (cutoff_range c _ x).1 (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (cutoff_range c _ x).2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [cutoff_limit c x] with m hm
      rw [hm,one_mul]
  have hb := le_of_tendsto_of_tendsto' lim ((((l₁.add l₂).add_const _).add_const _)) key
  rw [add_zero,zero_add,← N_sq md] at hb
  have h₀ := N_nonneg (μ := ν) (p := 2) dw
  have hr : 0 ≤ N ν 2 α + S * N ν (6/5) s :=
    add_nonneg (N_nonneg _) (mul_nonneg hS (N_nonneg _))
  rw [hN w,hN s] at b₄
  have hh : N ν 2 dw * N ν 2 dw ≤ N ν 2 dw * (N ν 2 α + S * N ν (6/5) s) := by
    have := mul_le_mul_of_nonneg_right hs (N_nonneg (μ := ν) (p := 6/5) s)
    nlinarith only [hb,b₃',b₄,this]
  rcases h₀.eq_or_lt with h | h
  · rwa [← h]
  · exact le_of_mul_le_mul_left hh h

end Curvature.ReferenceLapse
