import Curvature.Initial.LapseRecovery.Model
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Norm
import Curvature.Initial.EntireGraph
import Curvature.Initial.GraphMeasures.Bounds

/-!
# Lapse derivatives before applying Morrey

The Cartesian derivative of the ambient lapse is bounded by the
metric length of da. On a given horizontal plane the normal part
drops out, leaving only the projected gradient v. All differentiations
are taken on the open extension, including the endpoint slices.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LapseRecovery
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix frame length a Na gradA covVector projection
  gradLength tangentLength bulk leafSup)
open SpatialBounds (thetaSize vSharp vLength DqLength DvLength D2aLength)
open GraphExtension (plus U time)
open RicciCoordinates (Mat form field)
open Sobolev (axis classicalGradient)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {b c ε C : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {x : Ambient}

open Parabolic.Graph (slope lift pointMap)
open ForcedStrip.VectorTrace.Elliptic (form_le)
open PrefixTilt.Model (level lapse_eq gradient_eq length_sq)
local notation "I" => 𝓘(ℝ,Ambient)
def deviation (c : ℝ) (g : Field) (F : Label → ℝ) (x : Ambient) :=
  GraphExtension.lapse c g F x - 1

def slice (g : Field) (f dt : Label → ℝ) (s : ℝ) (y : Plane) := a g f dt (s,y) - 1

variable (h : GraphExtension.Chart g k b c (plus f))
    (P : Prefix b f dt) (he : EqOn (speed (plus f)) dt (box b))

variable (m : GraphMeasures.Data b g f dt) {s : ℝ}
include h

theorem smooth_deviation : ContDiffOn ℝ ∞ (deviation c g (plus f)) (U c (plus f)) :=
  h.smooth_lapse.sub contDiffOn_const

include he

theorem deviation_at (hw : w ∈ box b) :
    deviation c g (plus f) (Φ f w) = a g f dt w - 1 := by
  rw [deviation,h.lapse_at he hw]

theorem derivative_deviation (hw : w ∈ box b) (Y : Ambient) :
    fderiv ℝ (deviation c g (plus f)) (Φ f w) Y = form (g (Φ f w)) (gradA P.cap g f dt w) Y := by
  have hx := h.maps_original hw
  have ha : LocalLevels.lapse (Local.ambient g) (time c (plus f)) =ᶠ[𝓝 (Φ f w)]
      GraphExtension.lapse c g (plus f) :=
    (h.open_U.eventually_mem hx).mono fun _ hy => lapse_eq h hy
  have hb := (level h).metric.gradient_pairing
    (LocalLevels.lapse (Local.ambient g) (time c (plus f))) (Φ f w) Y
  rw [gradient_eq h hx,mvfderiv,mfderiv_eq_fderiv,ha.fderiv_eq] at hb
  unfold deviation
  rw [fderiv_sub_const,Propagation.grad_eq h P
    (by linarith [h.lower]) le_rfl he hw]
  exact hb.symm

include m

theorem ambient_bound (hw : w ∈ box b) :
    ‖fderiv ℝ (deviation c g (plus f)) (Φ f w)‖ ≤ 2 * gradLength P.cap g f dt w := by
  have hp : 0 ≤ gradLength P.cap g f dt w := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y => ?_
  rw [derivative_deviation h P he hw,Real.norm_eq_abs]
  have hh : length (g (Φ f w)) Y ≤ 2 * ‖Y‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [length_sq h,mul_pow]
    linarith [(m.bounds (Φ f w) Y).2,sq_nonneg ‖Y‖]
  exact (form_le (m.definite _) _ _).trans
    ((mul_le_mul_of_nonneg_left hh hp).trans_eq (by ring))

omit m in
theorem slice_eq (hs : s ∈ times b) :
    slice g f dt s = deviation c g (plus f) ∘ (fun y => Φ f (s,y)) :=
  funext fun _ => (deviation_at h he (show _ ∈ box b from ⟨hs,trivial⟩)).symm

theorem slice_smooth (hs : s ∈ times b) : ContDiff ℝ 1 (slice g f dt s) := by
  rw [slice_eq h he hs]
  apply contDiffOn_univ.mp
  have hh : ContDiff ℝ ∞ (fun y => Φ f (s,y)) :=
    pointMap.contDiff.comp (contDiff_id.prodMk (m.spatial hs))
  exact ((smooth_deviation h).comp hh.contDiffOn
    (fun _ _ => h.maps_original ⟨hs,trivial⟩)).of_le (by simp)

theorem slice_derivative (hs : s ∈ times b) (y v : Plane) :
    fderiv ℝ (slice g f dt s) y v =
      form (g (Φ f (s,y))) (vSharp P.cap g f dt (s,y)) (lift (slope f (s,y)) v) := by
  have hw : (s,y) ∈ box b := ⟨hs,trivial⟩
  have hd := ((smooth_deviation h).contDiffAt
    (h.open_U.mem_nhds (h.maps_original hw))).differentiableAt (by simp)
  have heq : fderiv ℝ (fun z => Φ f (s,z)) y v = lift (slope f (s,y)) v := by
    have hh := pointMap.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk
      ((m.spatial hs).differentiable (by simp) y).hasFDerivAt)
    refine (DFunLike.congr_fun hh.fderiv v).trans ?_
    change Parabolic.Graph.point v (fderiv ℝ (fun z => f (s,z)) y v) = _
    rw [EntireGraph.differential,m.gradient_eq hs]
    rfl
  have hφ : ContDiff ℝ ∞ (fun z => Φ f (s,z)) :=
    pointMap.contDiff.comp (contDiff_id.prodMk (m.spatial hs))
  have hn : form (g (Φ f (s,y))) (Parabolic.Graph.normal g f (s,y))
      (lift (slope f (s,y)) v) = 0 := by
    rw [← Parabolic.Graph.lift_sum]
    simp only [map_sum,map_smul,Parabolic.Graph.normal,Parabolic.Graph.form_N_X (m.definite _),
      smul_zero,Finset.sum_const_zero]
  rw [slice_eq h he hs,fderiv_comp y hd (hφ.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply,heq,derivative_deviation h P he hw,vSharp,
    map_sub,sub_apply,map_smul,smul_apply,hn,smul_zero,sub_zero]

theorem slice_gradient (hs : s ∈ times b) (y : Plane) :
    ‖classicalGradient (slice g f dt s) y‖ ≤ 2 * vLength P.cap g f dt (s,y) := by
  have hp : 0 ≤ vLength P.cap g f dt (s,y) := Real.sqrt_nonneg _
  rw [EntireGraph.norm_gradient]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [slice_derivative h P he m hs,Real.norm_eq_abs]
  have hh : length (g (Φ f (s,y))) (lift (slope f (s,y)) v) ≤ 2 * ‖v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [length_sq h,← Parabolic.Graph.gamma_form,mul_pow,show (2:ℝ)^2=4 by norm_num]
    exact (m.metric_bounds (s,y) ⟨hs,trivial⟩ v).2
  exact (form_le (m.definite _) _ _).trans
    ((mul_le_mul_of_nonneg_left hh hp).trans_eq (by ring))

end Curvature.Initial.LapseRecovery
