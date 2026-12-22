import Curvature.Initial.SelectedLog.Hessian
import Curvature.Initial.NormalLapseEstimate.Ambient

/-!
# From the projected Hilbert norm to the cap seminorm

The cap supremum tests the second argument on the tangent plane.
Symmetry of the scalar Hessian exchanges that slot with the
projected first slot used by the Hilbert norm.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedLog
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open ShellPointwise (gradLength)
open SelectedCartesian (da)
open Continuity (frame dV)
open Annulus.Defects (comparison)
open DiagonalCaps (H1real)
open ForcedStrip.VectorTrace.Elliptic (frame_sq form_le linear_le)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Inversion.Seed} (r : Bounds.Regular g u) (w : Sphere)
    {A B C η : ℝ}

local notation "M" => r.cartesian
local notation "p" => r.phase w
local notation "a" => r.a w
local notation "L" => Double.Phase.logA (r.phase w)
local notation "T" => gradLength r a

theorem grad_continuous : Continuous T := by
  have hd := (contDiffOn_univ.mp r.cartesian.dot_regular).continuous
  have hi := (contDiffOn_univ.mp r.cartesian.inverse_regular).continuous
  have ha := (a_smooth r w).continuous_fderiv (by norm_num)
  have he : Continuous (r.cartesian.grad a) := hi.clm_apply ha
  exact ((hd.clm_apply he).clm_apply he).sqrt

theorem mixed_continuous : Continuous (mixed r w a) := by
  have hd : Local.SmoothData g g := ⟨r.metric.smooth,r.metric.smooth,r.metric.positive,
    fun x => Matrix.isHermitian_iff_isSymm.mp (r.metric.positive x).isHermitian⟩
  have hf := NormalLapseEstimate.frame_continuous hd
  have hc : Continuous r.cartesian.Γ := (contDiffOn_univ.mp hd.patch.chart.smooth_christoffel).continuous
  have hn := (contDiffOn_univ.mp (p).normal_regular).continuous
  have hg := (contDiffOn_univ.mp r.cartesian.dot_regular).continuous
  have hp (i : Fin 3) : Continuous (fun x => r.project w x (frame (g x) i)) :=
    (hf i).sub (((hg.clm_apply hn).clm_apply (hf i)).smul hn)
  have ha := (a_smooth r w).continuous_fderiv (by norm_num)
  have hb := ((a_smooth r w).fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  refine Continuous.sqrt (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => Continuous.pow ?_ 2)
  exact ((hb.clm_apply (hp i)).clm_apply (hf j)).sub
    (ha.clm_apply ((hc.clm_apply (hp i)).clm_apply (hf j)))

include r in
theorem form_unit {x : Ambient} (H : Chart.Form Ambient) (v z : Ambient)
    (hv : Continuity.length (g x) v = 1) (hz : Continuity.length (g x) z = 1) :
    |H v z| ≤ Continuity.norm₂ (g x) (fun u y => H u y) := by
  have hp := r.metric.positive x
  have hh (i : Fin 3) := linear_le hp (H (frame (g x) i)) z
  have he := linear_le hp (H.flip z) v
  rw [hv,mul_one] at he
  refine he.trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_))
  have hi := hh i
  rw [hz,mul_one] at hi
  have hh := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs,Real.sq_sqrt (by positivity)] at hh
  exact hh

theorem real_le (x : Ambient) : ‖(p).realSize L x‖ ≤ mixed r w L x := by
  obtain ⟨z,hz,he,_⟩ := (p).real_attained (mem_univ x) L
  let H := (r.cartesian.hess L x).comp (r.project w x)
  have hh := form_unit r H z.2 z.1 hz.2.1 hz.1
  have hp : r.project w x z.2 = z.2 :=
    (p).project_fixed (mem_univ x) (((p).mem_plane (mem_univ x) _).mpr hz.2.2)
  rw [← he,norm_norm,Real.norm_eq_abs,
    r.cartesian.hess_symmetric (mem_univ x) (log_smooth r w).contDiffAt]
  change |r.cartesian.hess L x z.2 z.1| ≤ _
  change |r.cartesian.hess L x (r.project w x z.2) z.1| ≤ _ at hh
  rw [hp] at hh
  exact hh

theorem real_norm (μ : Measure Ambient) :
    eLpNorm ((p).realSize L) 2 μ ≤ eLpNorm (mixed r w L) 2 μ :=
  eLpNorm_mono fun x => (real_le r w x).trans (le_abs_self _)

end Curvature.Initial.SelectedLog
