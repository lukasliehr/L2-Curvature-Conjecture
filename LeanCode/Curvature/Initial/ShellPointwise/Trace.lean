import Curvature.Initial.ShellPointwise.Gradient
import Curvature.Initial.SelectedLog.Basic

/-!
# Exterior leaf estimates and the intrinsic graph norm

Use the graph area in the actual metric, including on the
physical exterior. A measurable embedding identifies the
coordinate area with the area on each level. The split into
the open core and its complement does not change the measure
of any point on the boundary.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ShellPointwise
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open Inversion (Seed)
open CapArea (frame)
open SelectedCartesian (da dN core core_open mem_outer)
open Bounds (GraphData Regular)
open RicciCoordinates (Mat form)
open Sobolev (axis classicalGradient)
open ShellOuter (Control)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


variable {C η : ℝ} {g k : Field} {u : Seed} {r : Regular g u}
    {w : Sphere} {x : Ambient}

open Cap.Outer (actual F)
open EntireGraph (Comparable)

private theorem majorize {μ : Measure Ambient} {f : Ambient → ℝ} {a : ℝ}
    (h : eLpNorm (F (frame w) (actual g k u)) 2 (μ.restrict Cap.Outer.region) ≤
      ENNReal.ofReal (C * η))
    (ha : 0 ≤ a)
    (he : ∀ x, ‖f x‖ ≤ a * ‖F (frame w) (actual g k u) x‖) :
    eLpNorm f 2 (μ.restrict coreᶜ) ≤ ENNReal.ofReal (a * C * η) := by
  rw [mul_assoc,ENNReal.ofReal_mul ha]
  have hs : coreᶜ ⊆ Cap.Outer.region := fun _ hx => mem_region hx
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall he) 2).trans
    (mul_le_mul_right ((eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl)).trans h) _)

section Graph
variable {Q : Mat 3} {f : Plane → ℝ} (h : Control r k C η)
    (hc : ∀ x, Comparable (g x)) (hQ : Qᵀ * Q = 1) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ y, ‖fderiv ℝ f y‖ ≤ 1/2) (w : Sphere)
include h hc hQ hf hs

theorem graph_gradient :
    eLpNorm (gradLength r (r.a w)) 2 ((EntireGraph.area Q g f).restrict coreᶜ) ≤
      ENNReal.ofReal (6 * C * η) := by
  refine majorize (h.graph_le (frame w) hQ hf hs) (by norm_num) (fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ gradLength r (r.a w) x from Real.sqrt_nonneg _)]
  exact grad_le h w x (hc x)

theorem graph_angular :
    eLpNorm (dPa r w) 2 ((EntireGraph.area Q g f).restrict coreᶜ) ≤
      ENNReal.ofReal (12 * C * η) := by
  refine majorize (h.graph_le (frame w) hQ hf hs) (by norm_num) (fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ dPa r w x from Real.sqrt_nonneg _)]
  exact dPa_le h w x (hc x)

theorem graph_log (ha : ∀ x, 1/2 ≤ r.a w x) :
    eLpNorm (gradLength r (r.phase w).logA) 2 ((EntireGraph.area Q g f).restrict coreᶜ) ≤
      ENNReal.ofReal (12 * C * η) := by
  refine (SelectedLog.grad_norm r w _ 2 ha).trans ((mul_le_mul_right
    (graph_gradient h hc hQ hf hs w) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

end Graph

variable (d : GraphData g u) (h : Control d.toRegular k C η)
    (w : Sphere)

include h in
theorem exterior_gradient :
    trace d w (gradLength d.toRegular (d.a w)) coreᶜ ≤ ENNReal.ofReal (6 * C * η) :=
  iSup_le fun s => graph_gradient h d.comparable (d.coords w).orthogonal
    ((d.coords w).slice_smooth s) ((d.coords w).slope s) w

include h in
theorem exterior_angular :
    trace d w (dPa d.toRegular w) coreᶜ ≤ ENNReal.ofReal (12 * C * η) :=
  iSup_le fun s => graph_angular h d.comparable (d.coords w).orthogonal
    ((d.coords w).slice_smooth s) ((d.coords w).slope s) w

include h in
theorem exterior_log (ha : ∀ x, 1/2 ≤ d.a w x) :
    trace d w (gradLength d.toRegular (d.phase w).logA) coreᶜ ≤ ENNReal.ofReal (12 * C * η) :=
  iSup_le fun s => graph_log h d.comparable (d.coords w).orthogonal
    ((d.coords w).slice_smooth s) ((d.coords w).slope s) w ha

theorem M_eq (f : Ambient → ℝ) :
    d.M w 2 f = ⨆ s, eLpNorm f 2 (area d w s) := by
  refine iSup_congr fun s => ?_
  have hm : MeasurableSet ((d.phase w).level s) :=
    MeasurableSet.univ.inter ((measurableSet_singleton s).preimage
      (d.spatial w).continuous.measurable)
  rw [area,← d.area_eq]
  exact ((MeasurableEmbedding.subtype_coe hm).eLpNorm_map_measure (μ := d.area w s)
    (g := f) (p := 2)).symm

private theorem split (μ : Measure Ambient) (f : Ambient → ℝ) :
    eLpNorm f 2 μ ≤ eLpNorm f 2 (μ.restrict core) + eLpNorm f 2 (μ.restrict coreᶜ) := by
  have he (ν : Measure Ambient) :
      eLpNorm f 2 ν ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := ν) (p := 2) two_ne_zero
  apply (ENNReal.pow_right_strictMono (by decide : (2:ℕ) ≠ 0)).le_iff_le.mp
  rw [add_sq,he,he,he,add_right_comm,← lintegral_add_measure,
    Measure.restrict_add_restrict_compl core_open.measurableSet]
  exact le_self_add

theorem combine {f : Ambient → ℝ} {A B : ℝ≥0∞}
    (hi : trace d w f core ≤ A) (he : trace d w f coreᶜ ≤ B) :
    d.M w 2 f ≤ A+B := by
  rw [M_eq]
  exact iSup_le fun s => (split _ _).trans (add_le_add
    ((le_iSup _ s).trans hi) ((le_iSup _ s).trans he))

theorem log_le (ha : ∀ x, 1/2 ≤ d.a w x) :
    d.M w 2 (gradLength d.toRegular (d.phase w).logA) ≤
      ENNReal.ofReal 2 * d.M w 2 (gradLength d.toRegular (d.a w)) := by
  rw [M_eq,M_eq]
  exact iSup_le fun s => (SelectedLog.grad_norm d.toRegular w (area d w s) 2 ha).trans
    (mul_le_mul_right (le_iSup (fun t => eLpNorm (gradLength d.toRegular (d.a w)) 2 (area d w t)) s) _)

end Curvature.Initial.ShellPointwise
