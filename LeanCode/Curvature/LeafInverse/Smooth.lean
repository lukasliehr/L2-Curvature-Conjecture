import Curvature.Geometry.OpenVolume
import Curvature.Green.Conventions.Volume
import Curvature.Green.Laplacian
import Curvature.LeafInverse.Inverse

/-!
# The leaf equation for smooth data

For `st:a25-leaf-inverse:inverse`. For smooth `u` and `F` and continuous `f` the test identity is a
pointwise equation. It is `Δ_g u = f + div_g(∑ F_i e_i)` for `σ = 0` and `Δ_g u = f + ∑ e_i F_i`
for `σ = 1`. The proof integrates by parts along each frame vector, and compact smooth tests
separate continuous functions.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LeafInverse
open Green (Covector pair)
open Harmonic (X laplacian volumeMeasure)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} (F : Frame g) (hg : IsRiemannian I g) {σ : ℝ} {f u φ : M → ℝ}
    {B : M → X}

/-- Compact smooth tests separate continuous functions. -/
theorem zero_of_tests {k : M → ℝ} (hk : Continuous k)
    (h : ∀ φ : M → ℝ, Green.Test univ ∞ φ → ∫ x, φ x * k x ∂volumeMeasure hg = 0) (x : M) :
    k x = 0 := by
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.toSmoothMetric.volumeMeasure_properties b₃).1
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace X M
  letI : (volumeMeasure hg).IsOpenPosMeasure := (hg.open_volume b₃).2
  have ha := ae_eq_zero_of_integral_contMDiff_smul_eq_zero (μ := volumeMeasure hg) I
    hk.locallyIntegrable fun φ hφ hc => h φ ((Green.test_univ φ).mpr ⟨hφ,hc⟩)
  exact congrFun ((hk.ae_eq_iff_eq (volumeMeasure hg) continuous_const).mp ha) x

/-- The sum of the derivatives `e_i F_i`. -/
def frameDivergence (F : Frame g) (B : M → X) (x : M) : ℝ :=
  ∑ i, mvfderiv I (fun x => B x i) x (F.e x i)

variable (hB : ∀ i, ContMDiff I ℝ₀ ∞ fun x => B x i)
include hB

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
theorem frameDivergence_continuous : Continuous (frameDivergence F B) :=
  continuous_finsetSum _ fun i _ =>
    vector_action_continuous (F.regular_one i) ((hB i).of_le (by simp))

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
theorem traceTerm_continuous : Continuous (traceTerm F hg B) :=
  continuous_finsetSum _ fun i _ => (F.trace_continuous hg i).mul (hB i).continuous

/-- Integration by parts along the frame. -/
theorem frame_parts (hφ : Green.Test univ ∞ φ) :
    Integrable (fun x => ∑ i, B x i * mvfderiv I φ x (F.e x i)) (volumeMeasure hg) ∧
    ∫ x, ∑ i, B x i * mvfderiv I φ x (F.e x i) ∂volumeMeasure hg =
      -∫ x, φ x * (frameDivergence F B x + traceTerm F hg B x) ∂volumeMeasure hg := by
  obtain ⟨hs,hk⟩ := (Green.test_univ φ).mp hφ
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.toSmoothMetric.volumeMeasure_properties b₃).1
  have key (i : Fin 3) :
      Integrable (fun x => B x i * mvfderiv I φ x (F.e x i)) (volumeMeasure hg) ∧
      Integrable (fun x => φ x * (mvfderiv I (fun x => B x i) x (F.e x i) +
        F.trace hg i x * B x i)) (volumeMeasure hg) ∧
      ∫ x, B x i * mvfderiv I φ x (F.e x i) ∂volumeMeasure hg =
        -∫ x, φ x * (mvfderiv I (fun x => B x i) x (F.e x i) +
          F.trace hg i x * B x i) ∂volumeMeasure hg := by
    let θ := fun x => φ x * B x i
    have hθ : ContMDiff I ℝ₀ ∞ θ := hs.mul (hB i)
    have hθk : HasCompactSupport θ := hk.mul_right
    obtain ⟨h₁,h₂,h₃⟩ : Integrable (fun x => θ x * hg.divergence (fun x => F.e x i) x)
        (volumeMeasure hg) ∧ Integrable (fun x => mvfderiv I θ x (F.e x i)) (volumeMeasure hg) ∧
        ∫ x, θ x * hg.divergence (fun x => F.e x i) x ∂volumeMeasure hg =
          -∫ x, mvfderiv I θ x (F.e x i) ∂volumeMeasure hg :=
      hg.toSmoothMetric.global_parts b₃ (F.regular_one i)
        (hθ.of_le (by simp)) (hθk.inter_right isClosed_closure)
    have h₄ : Integrable (fun x => φ x * mvfderiv I (fun x => B x i) x (F.e x i))
        (volumeMeasure hg) :=
      (hs.continuous.mul (vector_action_continuous (F.regular_one i)
        ((hB i).of_le (by simp)))).integrable_of_hasCompactSupport hk.mul_right
    have hd (x : M) : mvfderiv I θ x (F.e x i) =
        φ x * mvfderiv I (fun x => B x i) x (F.e x i) + B x i * mvfderiv I φ x (F.e x i) := by
      have h := mvfderiv_mul (hs.mdifferentiable (by simp) x)
        ((hB i).mdifferentiable (by simp) x)
      exact DFunLike.congr_fun h (F.e x i)
    have h₅ : (fun x => B x i * mvfderiv I φ x (F.e x i)) = fun x =>
        mvfderiv I θ x (F.e x i) - φ x * mvfderiv I (fun x => B x i) x (F.e x i) := by
      funext x
      rw [hd,add_sub_cancel_left]
    have h₆ : (fun x => φ x * (mvfderiv I (fun x => B x i) x (F.e x i) +
        F.trace hg i x * B x i)) = fun x =>
        φ x * mvfderiv I (fun x => B x i) x (F.e x i) +
          θ x * hg.divergence (fun x => F.e x i) x := by
      funext x
      change _ = _ + φ x * B x i * F.trace hg i x
      ring
    refine ⟨h₅ ▸ h₂.sub h₄,h₆ ▸ h₄.add h₁,?_⟩
    rw [h₅,h₆,integral_sub h₂ h₄,integral_add h₄ h₁,h₃]
    ring
  refine ⟨integrable_finsetSum _ fun i _ => (key i).1,?_⟩
  rw [integral_finsetSum _ fun i _ => (key i).1,Finset.sum_congr rfl fun i _ => (key i).2.2,
    Finset.sum_neg_distrib,← integral_finsetSum _ fun i _ => (key i).2.1]
  congr 2
  funext x
  rw [frameDivergence,traceTerm,← Finset.sum_add_distrib,Finset.mul_sum]

/-- The divergence of a field in the frame. -/
theorem divergence_frame (x : M) : hg.divergence (fun x => ∑ i, B x i • F.e x i) x =
    frameDivergence F B x + traceTerm F hg B x := by
  have hV : ContMDiff I (I).tangent 1 (T% fun x => ∑ i, B x i • F.e x i) :=
    ContMDiff.sum_section fun i _ => ((hB i).of_le (by simp)).smul_section (F.regular_one i)
  refine sub_eq_zero.mp (zero_of_tests hg (k := fun x => hg.divergence
    (fun x => ∑ i, B x i • F.e x i) x - (frameDivergence F B x + traceTerm F hg B x))
    ((hg.divergence_continuous hV).sub ((frameDivergence_continuous F hB).add
      (traceTerm_continuous F hg hB))) (fun φ hφ => ?_) x)
  obtain ⟨hs,hk⟩ := (Green.test_univ φ).mp hφ
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.toSmoothMetric.volumeMeasure_properties b₃).1
  obtain ⟨h₁,-,h₅⟩ : Integrable (fun x => φ x * hg.divergence
        (fun x => ∑ i, B x i • F.e x i) x) (volumeMeasure hg) ∧
      Integrable (fun x => mvfderiv I φ x (∑ i, B x i • F.e x i)) (volumeMeasure hg) ∧
      ∫ x, φ x * hg.divergence (fun x => ∑ i, B x i • F.e x i) x ∂volumeMeasure hg =
        -∫ x, mvfderiv I φ x (∑ i, B x i • F.e x i) ∂volumeMeasure hg :=
    hg.toSmoothMetric.global_parts b₃ hV (hs.of_le (by simp)) (hk.inter_right isClosed_closure)
  have h₄ : Integrable (fun x => φ x * (frameDivergence F B x + traceTerm F hg B x))
      (volumeMeasure hg) := (hs.continuous.mul ((frameDivergence_continuous F hB).add
    (traceTerm_continuous F hg hB))).integrable_of_hasCompactSupport hk.mul_right
  simp only [mul_sub]
  have h₆ : (fun x => mvfderiv I φ x (∑ i, B x i • F.e x i)) =
      fun x => ∑ i, B x i * mvfderiv I φ x (F.e x i) := by
    funext x
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul]
  rw [integral_sub h₁ h₄,h₅,h₆,(frame_parts F hg hB hφ).2,neg_neg,sub_self]

/-- The leaf equation for smooth data. -/
theorem leafEquation_smooth_iff (hu : ContMDiff I ℝ₀ ∞ u) (hf : Continuous f) :
    LeafEquation F hg σ (mvfderiv I u) f B ↔ ∀ x, laplacian hg u x =
      f x + frameDivergence F B x + (1-σ) * traceTerm F hg B x := by
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.toSmoothMetric.volumeMeasure_properties b₃).1
  have hc₁ := frameDivergence_continuous F hB
  have hc₂ := traceTerm_continuous F hg hB
  have hL : Continuous (laplacian hg u) :=
    hg.divergence_continuous (ReferenceLapse.gradient_field hg hu)
  let k := fun x => laplacian hg u x -
    (f x + frameDivergence F B x + (1-σ) * traceTerm F hg B x)
  have hk : Continuous k := hL.sub ((hf.add hc₁).add (continuous_const.mul hc₂))
  have key (φ : M → ℝ) (hφ : Green.Test univ ∞ φ) :
      (∫ x, pair g (mvfderiv I u) (mvfderiv I φ) x ∂volumeMeasure hg =
        -(∫ x, (f x - σ * ∑ i, F.trace hg i x * B x i) * φ x ∂volumeMeasure hg) +
          ∫ x, ∑ i, B x i * mvfderiv I φ x (F.e x i) ∂volumeMeasure hg) ↔
      ∫ x, φ x * k x ∂volumeMeasure hg = 0 := by
    obtain ⟨hs,hK⟩ := (Green.test_univ φ).mp hφ
    have hi {w : M → ℝ} (hw : Continuous w) : Integrable (fun x => φ x * w x)
        (volumeMeasure hg) :=
      (hs.continuous.mul hw).integrable_of_hasCompactSupport hK.mul_right
    obtain ⟨-,-,h₁⟩ := Green.laplacian_parts hg isOpen_univ (hu.contMDiffOn.of_le
      (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) (ψ := φ)
      ⟨hφ.1.of_le (by simp),hφ.2⟩
    rw [Measure.restrict_univ] at h₁
    have h₂ : ∫ x, (f x - σ * ∑ i, F.trace hg i x * B x i) * φ x ∂volumeMeasure hg =
        ∫ x, φ x * (f x - σ * traceTerm F hg B x) ∂volumeMeasure hg :=
      integral_congr_ae (.of_forall fun x => mul_comm _ _)
    have h₃ : ∫ x, φ x * k x ∂volumeMeasure hg =
        (∫ x, φ x * laplacian hg u x ∂volumeMeasure hg) -
          ((∫ x, φ x * (f x - σ * traceTerm F hg B x) ∂volumeMeasure hg) +
            ∫ x, φ x * (frameDivergence F B x + traceTerm F hg B x) ∂volumeMeasure hg) := by
      have i₁ : Integrable (fun x => φ x * (f x - σ * traceTerm F hg B x)) (volumeMeasure hg) :=
        hi (hf.sub (continuous_const.mul hc₂))
      have i₂ : Integrable (fun x => φ x * (frameDivergence F B x + traceTerm F hg B x))
          (volumeMeasure hg) := hi (hc₁.add hc₂)
      have i₃ : Integrable (fun x => φ x * (f x - σ * traceTerm F hg B x) +
          φ x * (frameDivergence F B x + traceTerm F hg B x)) (volumeMeasure hg) := i₁.add i₂
      rw [← integral_add i₁ i₂,← integral_sub (hi hL) i₃]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [k]
      ring
    rw [h₂,(frame_parts F hg hB hφ).2,h₃,h₁]
    constructor <;> intro h <;> linarith
  constructor
  · intro h x
    exact sub_eq_zero.mp (zero_of_tests hg hk (fun φ hφ => (key φ hφ).mp (h φ hφ)) x)
  · intro h φ hφ
    refine (key φ hφ).mpr ?_
    have hz : k = 0 := funext fun x => sub_eq_zero.mpr (h x)
    simp only [hz,Pi.zero_apply,mul_zero,integral_zero]

/-- At `σ = 0` the test identity is `Δ_g u = f + div_g(∑ F_i e_i)`. -/
theorem leafEquation_zero_iff (hu : ContMDiff I ℝ₀ ∞ u) (hf : Continuous f) :
    LeafEquation F hg 0 (mvfderiv I u) f B ↔
      ∀ x, laplacian hg u x = f x + hg.divergence (fun x => ∑ i, B x i • F.e x i) x := by
  rw [leafEquation_smooth_iff F hg hB hu hf]
  simp only [divergence_frame F hg hB,sub_zero,one_mul,add_assoc]

/-- At `σ = 1` the test identity is `Δ_g u = f + ∑ e_i F_i`. -/
theorem leafEquation_one_iff (hu : ContMDiff I ℝ₀ ∞ u) (hf : Continuous f) :
    LeafEquation F hg 1 (mvfderiv I u) f B ↔ ∀ x, laplacian hg u x =
      f x + ∑ i, mvfderiv I (fun x => B x i) x (F.e x i) := by
  rw [leafEquation_smooth_iff F hg hB hu hf]
  simp only [sub_self,zero_mul,add_zero,frameDivergence]

end Curvature.LeafInverse
