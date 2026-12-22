import Curvature.Initial.RowProjection.Family

/-!
# Complete angular derivative and the second-norm increment

Differentiate the spatial differential on the moving test vector.
Commuting the Cartesian and angular derivatives uses smooth radial
extensions. The two remaining terms have the (G2) normal bound.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowProjection
open Angular (Sphere Space planeAt)
open AngularChain (d)
open CapArea (frame)
open Sobolev (Gradient axis classicalGradient)
open StructuredSymbol (Pair)
open DiagonalCaps (Geometry H1real)
open RowFields (lower upper unit projection axis_le grad_pair)
open ForcedStrip.Low (symbolLength symbols)
open ForcedStrip.VectorTrace.Elliptic (form_le)
open SelectedCartesian (sum3 on_axes)
open Double (Metric Phase)
local notation "J" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open AngularIncrement (angular)
open Coercivity (radial radial_unit)

def angleCost (C : ℝ) := 40 * C * (4*C) + 4 * (8*C)

theorem angleCost_nonneg {C : ℝ} (hc : 0 ≤ C) : 0 ≤ angleCost C := by
  unfold angleCost
  positivity

namespace Family
variable {P : Pair} {u : Space × Sphere → ℝ} {W : ℝ}
    (h : Family P u W) (q : Probe P) (w : Sphere)
local notation "A" => AngularIncrement.spatial u

include h

theorem differential (e : planeAt w) (x : Space) :
    angular (value P q u) w e x =
      ⟪A (x,w),angular (projected P q) w e x⟫ +
      ⟪angular A w e x,projected P q (x,w)⟫ := by
  let f := (fun z => A (x,z)) ∘ radial
  let g := (fun z => projected P q (x,z)) ∘ radial
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ (fun z => A (x,z)) :=
    (AngularIncrement.spatial_smooth h.smooth).comp (contMDiff_const.prodMk contMDiff_id)
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ (fun z => projected P q (x,z)) :=
    (project_joint P q).comp (contMDiff_const.prodMk contMDiff_id)
  have he : (fun z => value P q u (x,z)) ∘ radial = fun z => ⟪f z,g z⟫ :=
    funext fun _ => gradient_pair _ _ _
  rw [angular,d,he,fderiv_inner_apply ℝ ((AngularChain.extension (hf w)).differentiableAt (by simp))
    ((AngularChain.extension (hg w)).differentiableAt (by simp))]
  simp only [Function.comp_apply,radial_unit]
  rfl

theorem angular_bound (e : planeAt w) (he : ‖e‖ = 1) (x : Space) :
    ‖angular (value P q u) w e x‖ ≤ 40 * P.C₁ * ‖A (x,w)‖ + 4 * ‖angular A w e x‖ := by
  rw [h.differential q w e x]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm ..).trans
      ((mul_le_mul_of_nonneg_left (projected_angular P q w e he x) (norm_nonneg _)).trans_eq
        (mul_comm ..))
  exact (norm_inner_le_norm ..).trans
    ((mul_le_mul_of_nonneg_left (projected_bound P q w x) (norm_nonneg _)).trans_eq
      (mul_comm ..))

omit w in
theorem angular_size : AngularIncrement.Bound (value P q u) (angleCost P.C₁ * W) := by
  intro w e he
  let a := fun x => ‖A (x,w)‖
  let b := fun x => ‖angular A w e x‖
  have hf := (Cap.gradient_smooth (h.slice_smooth w)).continuous
  have hg : Continuous (angular A w e) := by
    rw [show angular A w e = classicalGradient (angular u w e) from
      funext (AngularIncrement.gradient_angular h.smooth w e)]
    exact (Cap.gradient_smooth (h.smooth_mixed w e)).continuous
  have ha : Continuous a := hf.norm
  have hb : Continuous b := hg.norm
  have hl : eLpNorm a 2 volume ≤ ENNReal.ofReal (4 * P.C₁ * W) :=
    (eLpNorm_norm (f := classicalGradient (slice u w))).trans_le (gradient_two (h.scalar w).two)
  have hr : eLpNorm b 2 volume ≤ ENNReal.ofReal (8 * P.C₁ * W) :=
    (eLpNorm_norm (f := angular A w e)).trans_le (h.spatial_angular w e he)
  have hp := zero_le_one.trans P.C₁_ge
  have hw := h.nonneg
  have hh := eLpNorm_add_le (μ := volume) (ha.aestronglyMeasurable.const_smul (40 * P.C₁))
    (hb.aestronglyMeasurable.const_smul (4:ℝ)) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [eLpNorm_const_smul,eLpNorm_const_smul,Real.enorm_of_nonneg (by positivity : 0 ≤ 40 * P.C₁),
    Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at hh
  refine (eLpNorm_mono_real (g := (40 * P.C₁) • a + (4:ℝ) • b)
    (h.angular_bound q w e he)).trans (hh.trans ((add_le_add (mul_le_mul_right hl _)
      (mul_le_mul_right hr _)).trans_eq ?_))
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 40 * P.C₁),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ← ENNReal.ofReal_add (by positivity) (by positivity),angleCost]
  congr 1
  ring

theorem increment {ν : Sphere} {c : ℝ} (hc : ‖w.val - ν.val‖ ≤ c) :
    eLpNorm (component P q w (slice u w) - component P q ν (slice u ν)) 2 volume ≤
      ENNReal.ofReal (π/2 * (angleCost P.C₁ * W) * c) := by
  have hp := angleCost_nonneg (zero_le_one.trans P.C₁_ge)
  have hw := h.nonneg
  exact (AngularIncrement.increment (h.smooth_value q) (by positivity)
    (h.angular_size q) ν w).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hc
      (by positivity)))

end Family

end Curvature.Initial.RowProjection
