import Curvature.Initial.CapFactor.Basic
import Curvature.Initial.RowRegular.Scalar
import Curvature.Initial.RowFields.Scalar

/-!
# The lapse-weighted scalar symbol

The full smooth symbol is used for the undifferentiated value.
Only its remainder survives after spatial differentiation.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapAmplitude
open Angular (Sphere Space)
open StructuredSymbol (Pair Symbol weighted gradientSize)
open DiagonalCaps (Geometry Side)
open RicciCoordinates (Mat)
open CapFactor (Data)
open RowFields (grad_pair part_gradient part)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {P : Pair} {s t : Side P.caps} {b : Symbol P.G.R₀}
    {D E K Cco cT : ℝ} {A : Mat 3} (h : Data P s t b D E K Cco cT A)

theorem lapse_smooth (P : Pair) : ContMDiff I 𝓘(ℝ,ℝ) ∞
    (fun z : Space × Sphere => P.G.a z.2 z.1) :=
  RowRegular.restrict fun x w => SelectedCartesian.radial_a (RowFields.regular P) w x

theorem lapse_bound (P : Pair) (x : Space) (w : Sphere) : ‖(P.G.a w x : ℂ)‖ ≤ 2 := by
  obtain ⟨hl,hu⟩ := P.g2.lapse_bounds w x
  rw [Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ P.G.a w x)]
  linarith

theorem lapse_diff (P : Pair) (w : Sphere) (x : Space) : DifferentiableAt ℝ (P.G.a w) x :=
  (contDiffOn_univ.mp (P.G.phase w).a_regular).differentiable (by norm_num) x

theorem value_derivative (b : Symbol P.G.R₀) (w : Sphere) (x : Space) :
    fderiv ℝ (fun y => b.value (y,w)) x = fderiv ℝ (b.r w) x := by
  change fderiv ℝ (fun y => b.background w + b.r w y) x = _
  rw [fderiv_const_add]

theorem weighted_derivative (P : Pair) (b : Symbol P.G.R₀) (w : Sphere) (x v : Space) :
    fderiv ℝ (fun y => weighted P.G b 1 (y,w)) x v =
      b.value (x,w) * (fderiv ℝ (P.G.a w) x v : ℂ) +
        (P.G.a w x : ℂ) * fderiv ℝ (b.r w) x v := by
  have ha := Complex.ofRealCLM.hasFDerivAt.comp x (lapse_diff P w x).hasFDerivAt
  have hb := ((b.value_spatial w).differentiable (by norm_num) x).hasFDerivAt
  have he : (fun y => weighted P.G b 1 (y,w)) =
      (fun y => b.value (y,w)) * (Complex.ofRealCLM ∘ P.G.a w) := by
    funext y
    simp [weighted]
  rw [he,(hb.mul ha).fderiv,value_derivative (P := P)]
  rfl

theorem gradient_bound (P : Pair) {f : Space → ℂ} {x : Space} (hf : DifferentiableAt ℝ f x)
    (v : Space) :
    ‖fderiv ℝ f x v‖ ≤ 2 * gradientSize P.G.metric f x * P.G.metric.length x v := by
  have he (j : Bool) : |fderiv ℝ (part j f) x v| ≤
      gradientSize P.G.metric f x * P.G.metric.length x v :=
    (grad_pair P _ _ _).trans (mul_le_mul_of_nonneg_right
      (part_gradient P j f x) (Real.sqrt_nonneg _))
  have hr : fderiv ℝ (part false f) x v = (fderiv ℝ f x v).re :=
    DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv v
  have hi : fderiv ℝ (part true f) x v = (fderiv ℝ f x v).im :=
    DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv v
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [← hr,← hi,mul_assoc,two_mul]
  exact add_le_add (he false) (he true)

include h

theorem weighted_smooth : ContMDiff I 𝓘(ℝ,ℂ) ∞ (weighted P.G b 1) := by
  unfold weighted
  simp only [pow_one]
  have hmul : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
  exact hmul.contMDiff.comp (h.smooth.prodMk_space
    (Complex.ofRealCLM.contDiff.contMDiff.comp (lapse_smooth P)))

theorem weighted_bounded : Bounds.Bounded (weighted P.G b 1) := by
  have hd := zero_le_one.trans h.size
  refine ⟨(weighted_smooth h).continuous.measurable,D*2,by positivity,fun z => ?_⟩
  rw [weighted,pow_one,norm_mul]
  exact mul_le_mul (h.value.value_le hd z) (lapse_bound P z.1 z.2) (norm_nonneg _) hd

end Curvature.Initial.CapAmplitude
