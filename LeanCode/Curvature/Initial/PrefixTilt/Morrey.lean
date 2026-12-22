import Curvature.Initial.PrefixTilt.Bulk
import Curvature.Initial.LapseRecovery.Morrey

/-!
# Pointwise tilt at every time

For `st:PI-regx:forced-strip:tilt`, apply the plane estimate to
the Cartesian vector N − ∂z on the actual graph at time s.
The slice differential is evaluated with s fixed even at a cap.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PrefixTilt
open Parabolic.Graph (Field Ambient Label Plane Φ speed labels)
open Continuity (times box region bulk leafSup Prefix gradLength tangentLength thetaLength)
open SpatialBounds (thetaSize firstLength secondLength normalError partialLength)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open FirstOrder (stripVolume)
open FirstOrder.Metric (metricCost metricCost_nonneg)
open Sobolev (axis)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

open Parabolic.Graph (pointMap slope X)
open Sobolev (classicalGradient)

def slice (c : ℝ) (g : Field) (f : Label → ℝ) (s : ℝ) (y : Plane) :=
  vector c g f none (Φ f (s,y))

section
variable (h : GraphExtension.Chart g k b c (plus f))
    (m : GraphMeasures.Data b g f dt) {s : ℝ}

include h m in
theorem slice_smooth (hs : s ∈ times b) : ContDiff ℝ ∞ (slice c g f s) :=
  (vector_smooth h none).comp_contDiff (pointMap.contDiff.comp (contDiff_id.prodMk (m.spatial hs)))
    fun y => h.maps_original (show (s,y) ∈ box b from ⟨hs,trivial⟩)

include m in
theorem chart_axis (hs : s ∈ times b) (y : Plane) (i : Fin 2) :
    fderiv ℝ (fun z => Φ f (s,z)) y (axis i) = X (slope f (s,y)) i := by
  have hh := pointMap.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk
    ((m.spatial hs).differentiable (by simp) y).hasFDerivAt)
  refine (DFunLike.congr_fun hh.fderiv (axis i)).trans ?_
  change Parabolic.Graph.point (axis i) (fderiv ℝ (fun z => f (s,z)) y (axis i)) = _
  rw [EntireGraph.differential,m.gradient_eq hs,← Parabolic.Graph.lift_axis]
  rfl

include h m in
theorem slice_bound (hs : s ∈ times b) (y : Plane) :
    ‖classicalGradient (slice c g f s) y‖ ≤ 2000 *
      (magnitude c g f (Φ f (s,y)) + partialLength g (Φ f (s,y))) := by
  let x := Φ f (s,y)
  let r := magnitude c g f x
  let t := partialLength g x
  let n := GraphExtension.normal c g (plus f)
  have hr : 0 ≤ r := magnitude_nonneg ..
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hw : (s,y) ∈ box b := ⟨hs,trivial⟩
  have hn := (h.smooth_normal.contDiffAt
    (h.open_U.mem_nhds (h.maps_original hw))).differentiableAt (by simp)
  have hφ : ContDiff ℝ ∞ (fun z => Φ f (s,z)) :=
    pointMap.contDiff.comp (contDiff_id.prodMk (m.spatial hs))
  have hi (i : Fin 2) : ‖classicalGradient (slice c g f s) y i‖ ≤ 1000 * (r+t) := by
    let V := X (slope f (s,y)) i
    have he : classicalGradient (slice c g f s) y i = fderiv ℝ n x V := by
      change fderiv ℝ (fun z => n (Φ f (s,z)) - axis 2) y (axis i) = _
      rw [fderiv_sub_const]
      change fderiv ℝ (n ∘ (fun z => Φ f (s,z))) y (axis i) = _
      rw [fderiv_comp y hn (hφ.differentiable (by simp) y),ContinuousLinearMap.comp_apply,
        chart_axis m hs]
    have hv : ‖V‖ ≤ 2 := ConnectionTrace.X_le (m.tilt _ hw) i
    have hh := (action_le c g f x V).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv hr) (by norm_num))
    have hg := (christ_le m x V (n x)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hv (by change 0 ≤ 243*t; positivity))
      (show ‖n x‖ ≤ 2 from normal_norm h m hw) (norm_nonneg _) (by change 0 ≤ 243*t*2; positivity))
    rw [he,show fderiv ℝ n x V = Propagation.normalDerivative c g (plus f) x V -
      Chart.christoffel (field g) x V (n x) from (add_sub_cancel_right _ _).symm]
    refine (norm_sub_le ..).trans ((add_le_add hh hg).trans ?_)
    change 3 * (2*r) + 243*t*2*2 ≤ _
    linarith
  change _ ≤ 2000*(r+t)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Sobolev.gradient_norm_sq,Fin.sum_univ_two]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hi 0) 2,
    pow_le_pow_left₀ (norm_nonneg _) (hi 1) 2,sq_nonneg (r+t)]

end

def tiltK (C : ℝ) := ENNReal.ofReal LapseRecovery.planeCost *
  (entriesK C + 2000 * (entriesK C + ENNReal.ofReal (metricCost C)))

theorem tiltK_finite (C : ℝ) : tiltK C < ⊤ := by
  have := entriesK_finite C
  unfold tiltK
  finiteness

variable (H : NormalizedPrefix C ε g k Q u b)
local notation "g'" => rotate Q g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "t₀" => H.prefix.cap
local notation "τ" => T b H.prefix.cap ε (rotate Q g) u.solution.f u.solution.dt
include H

theorem point_tilt (hw : w ∈ box b) :
    ‖Parabolic.Graph.normal g' f' w - axis 2‖ₑ ≤ tiltK C * τ := by
  obtain ⟨c,_,_,h,he⟩ := extension H
  obtain ⟨s,y⟩ := w
  have hs : s ∈ times b := hw.1
  have ht := LapseRecovery.plane ((slice_smooth h H.measures hs).of_le (by simp)) y
  have hu := entry_leaf H h he hs
  have hv : eLpNorm (slice c g' f' s) 4 volume ≤ entriesK C * τ :=
    (eLpNorm_mono fun z => (vector_le c g' f' (Φ f' (s,z)) none).trans (le_abs_self _)).trans hu
  let B := fun z => magnitude c g' f' (Φ f' (s,z))
  let G := fun z => partialLength g' (Φ f' (s,z))
  have hg : eLpNorm G 4 volume ≤ ENNReal.ofReal (metricCost C) * τ :=
    (metric_trace H (Or.inr rfl) hs).trans (mul_le_mul_right (eps_le ..) _)
  have hB : Continuous B := Parabolic.Graph.slice_continuous
    ((magnitude_cont h).comp H.measures.smooth_graph.continuousOn (FirstOrder.maps b f')) hs
  have hG : Continuous G := Parabolic.Graph.slice_continuous
    ((partial_continuous H.measures.metric).comp_continuousOn H.measures.smooth_graph.continuousOn) hs
  have hd : eLpNorm (classicalGradient (slice c g' f' s)) 4 volume ≤
      2000 * ((entriesK C + ENNReal.ofReal (metricCost C)) * τ) := by
    have hh : ∀ᵐ z ∂volume, ‖classicalGradient (slice c g' f' s) z‖ ≤ 2000 * ‖(B+G) z‖ :=
      .of_forall fun z => (slice_bound h H.measures hs z).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hh 4).trans ?_
    rw [ENNReal.ofReal_ofNat,add_mul]
    exact mul_le_mul_right ((eLpNorm_add_le hB.aestronglyMeasurable hG.aestronglyMeasurable
      (by norm_num)).trans (add_le_add hu hg)) _
  have hx : slice c g' f' s y = Parabolic.Graph.normal g' f' (s,y) - axis 2 := by
    simp only [slice,vector,h.normal_at hw]
  rw [← hx,tiltK,mul_assoc,add_mul,mul_assoc]
  exact ht.trans (mul_le_mul_right (add_le_add hv hd) _)

end Curvature.Initial.PrefixTilt
