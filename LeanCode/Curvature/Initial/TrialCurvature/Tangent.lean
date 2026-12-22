import Curvature.Initial.TrialCurvature.Plane

/-!
# Tangential slots of the differentiated second form

Differentiate both graph tangent vectors as well as the form
itself. The two graph Hessian terms and both ambient Christoffel
corrections are lower order. The derivative of the entries is
estimated by differentiating the resolved graph formula.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.TrialCurvature
open Parabolic.Graph (Field Ambient Label Plane Φ speed labels weight hessian spatial slope
  metric X tangent theta mean)
open Continuity (times box region bulk leafSup Prefix gradLength tangentLength thetaLength
  ricciLength tensorLength derivativeLength)
open SpatialBounds (thetaSize D2aLength partialLength)
open NormalizedPrefix (secondPartialLength)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open FirstOrder (stripVolume)
open Sobolev (axis)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

open Propagation (shape derivativeShape)
open ConnectionTrace (X_le)
variable (h : GraphExtension.Chart g k b c (plus f))
    (P : Prefix b f dt) (he : EqOn (speed (plus f)) dt (box b))
    (m : GraphMeasures.Data b g f dt)
local notation "p" => Φ f w
local notation "θ" => thetaSize P.cap g f dt
local notation "δ" => gradLength P.cap g f dt
local notation "A" => IncomingCoefficients.A g f
local notation "Z" => lowerOrder P.cap g k f dt
local notation "R" => forcing P.cap g k f dt

local notation "χ" => shape c g (plus f)
local notation "e" => graphVector f w

include h

include P in
theorem shape_at (hw : w ∈ box b) (j r : Fin 2) :
    χ p (e j) (e r) = theta g f w j r := by
  rw [Propagation.shape_eq h,h.second_at P hw]
  exact P.theta_tangent (Local.of_radius h.prepared.toData) hw _ _

theorem shape_size (hw : w ∈ box b) :
    Continuity.norm₂ (g p) (fun v z => χ p v z) = θ w := by
  unfold thetaSize
  exact congrArg (Continuity.norm₂ _) (funext fun v => funext fun z =>
    (Propagation.shape_eq h p v z).trans (h.second_at P hw v z))

include P

theorem derivative_entry (hw : w ∈ box b) (i j r : Fin 2) :
    spatial i (fun z => theta g f z j r) w =
      (fderiv ℝ χ p (e i) (e j) (e r) + χ p (hessian f w i j • axis 2) (e r)) +
        χ p (e j) (hessian f w i r • axis 2) := by
  have ht (a : Fin 2) : HasLineDerivAt ℝ (fun y => tangent f a (w.1,y))
      (hessian f w i a • axis (2 : Fin 3)) w.2 (axis i) := by
    rw [← ConnectionTrace.point_vertical_smul,← P.spatial_regular.spatial_tangent hw]
    have hh := (P.spatial_regular.contDiff_tangent hw.1 a).differentiable one_ne_zero w.2
    rw [spatial,hh.lineDeriv_eq_fderiv]
    exact hh.hasFDerivAt.hasLineDerivAt _
  have hx := line_graph P hw i
  have hd := ((Propagation.shape_smooth h).contDiffAt
    (h.open_U.mem_nhds (h.maps_original hw))).differentiableAt (by simp)
  have he : (fun y => theta g f (w.1,y) j r) =
      fun y => χ (Φ f (w.1,y)) (tangent f j (w.1,y)) (tangent f r (w.1,y)) :=
    funext fun y => (shape_at h P (show (w.1,y) ∈ box b from ⟨hw.1,trivial⟩) j r).symm
  have hline := (P.spatial_regular.contDiff_graph hw.1).differentiable one_ne_zero w.2
  have hX := (hline.hasFDerivAt.hasLineDerivAt (axis i)).unique hx
  have hf := (hd.hasFDerivAt.comp w.2 hline.hasFDerivAt).hasLineDerivAt (axis i)
  rw [ContinuousLinearMap.comp_apply,hX] at hf
  unfold HasLineDerivAt at ht hf
  have hh := (hf.clm_apply (ht j)).clm_apply (ht r)
  rw [spatial,he]
  apply HasLineDerivAt.lineDeriv
  unfold HasLineDerivAt
  simpa only [Function.comp_apply,zero_smul,add_zero,add_apply] using! hh

theorem entry_diff (hw : w ∈ box b) (j r : Fin 2) :
    DifferentiableAt ℝ (fun y => theta g f (w.1,y) j r) w.2 := by
  have hd := ((Propagation.shape_smooth h).contDiffAt
    (h.open_U.mem_nhds (h.maps_original hw))).differentiableAt (by simp)
  have hl := (P.spatial_regular.contDiff_graph hw.1).differentiable one_ne_zero w.2
  have he : (fun y => theta g f (w.1,y) j r) =
      fun y => χ (Φ f (w.1,y)) (tangent f j (w.1,y)) (tangent f r (w.1,y)) :=
    funext fun y => (shape_at h P (show (w.1,y) ∈ box b from ⟨hw.1,trivial⟩) j r).symm
  rw [he]
  exact ((hd.comp w.2 hl).clm_apply
    ((P.spatial_regular.contDiff_tangent hw.1 j).differentiable one_ne_zero w.2)).clm_apply
      ((P.spatial_regular.contDiff_tangent hw.1 r).differentiable one_ne_zero w.2)

include he m

theorem entry_bound (hw : w ∈ box b) (i j r : Fin 2) :
    |spatial i (fun z => theta g f z j r) w| ≤
      2 * thirdSize f w + 16000000 * R w := by
  have ht : |theta g f w j r| ≤ 81 * Z w := by
    have hh := ConnectionTrace.theta_bound m.definite (m.bounds _) (m.tilt _ hw) j r
    rw [ConnectionTrace.shape_eq P (Local.of_radius h.prepared.toData) hw] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (lower_terms P.cap g k f dt w).2.1 (by norm_num))
  have hv := weight_jet h P he m hw i
  have hk := ((hessian_jet h P m hw i j r).add (correction_jet h P m hw i j r)).neg
  have hh := hk.congr (G := fun z => weight g f z * theta g f z j r) fun y => by
    rw [resolved P m (show (w.1,y) ∈ box b from ⟨hw.1,trivial⟩)]
    ring
  let dT := spatial i (fun z => theta g f z j r) w
  have hj : Jet i w (fun z => theta g f z j r) (81 * Z w) |dT| :=
    ⟨entry_diff h P hw j r,ht,le_rfl⟩
  have hb := hh.bound
  rw [hv.product_eq hj] at hb
  have hl := (abs_sub ((weight g f w * dT) + theta g f w j r * spatial i (weight g f) w)
    (theta g f w j r * spatial i (weight g f) w))
  rw [add_sub_cancel_right,abs_mul,abs_of_pos (show 0 < weight g f w from
    Parabolic.Graph.W_pos (m.definite _) _)] at hl
  have hp := mul_le_mul ht hv.bound (abs_nonneg _) ((abs_nonneg _).trans ht)
  rw [← abs_mul] at hp
  change |dT| ≤ _
  change |weight g f w * dT + theta g f w j r * spatial i (weight g f) w| ≤ _ at hb
  linarith only [hb,hl,hp,mul_le_mul_of_nonneg_right (weight_lower m w) (abs_nonneg dT),
    (forcing_terms P.cap g k f dt w).2.2.2.2.2,forcing_nonneg P.cap g k f dt w]

theorem tangent_bound (hw : w ∈ box b) (i j r : Fin 2) :
    |derivativeShape c g (plus f) p (e i) (e j) (e r)| ≤
      2 * thirdSize f w + 17000000 * R w := by
  have hv (l : Fin 2) : ‖e l‖ ≤ 2 := X_le (m.tilt _ hw) l
  let G := Chart.christoffel (field g) p
  let D := fun l => hessian f w i l • axis (2:Fin 3) + G (e i) (e l)
  have hd (l : Fin 2) : ‖D l‖ ≤ 2268 * Z w := by
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Sobolev.norm_axis,mul_one,Real.norm_eq_abs]
    have ht : 0 ≤ partialLength g p := Real.sqrt_nonneg _
    have hg : ‖G (e i) (e l)‖ ≤ 243 * Z w * 2 * 2 :=
      (PrefixTilt.christ_le m p (e i) (e l)).trans (by
        have := (lower_terms P.cap g k f dt w).2.2.1
        have := lower_nonneg P.cap g k f dt w
        gcongr <;> apply hv)
    linarith only [height_entry h P m hw i l,hg]
  have hsize := (shape_size h P hw).trans_le (lower_terms P.cap g k f dt w).2.1
  have hsize₀ : 0 ≤ Continuity.norm₂ (g p) (fun u y => χ p u y) := Real.sqrt_nonneg _
  have hn := lower_nonneg P.cap g k f dt w
  have hz := (forcing_terms P.cap g k f dt w).2.2.2.2.2
  have h₁ : |χ p (D j) (e r)| ≤ 163296 * R w := by
    refine (bilinear_bound h m p _ _ _).trans
      ((show _ ≤ 36 * (2268 * Z w) * 2 * Z w by gcongr; exact hd j; exact hv r).trans ?_)
    linarith only [hz]
  have h₂ : |χ p (e j) (D r)| ≤ 163296 * R w := by
    refine (bilinear_bound h m p _ _ _).trans
      ((show _ ≤ 36 * 2 * (2268 * Z w) * Z w by gcongr; exact hv j; exact hd r).trans ?_)
    linarith only [hz]
  have hh : derivativeShape c g (plus f) p (e i) (e j) (e r) =
      spatial i (fun z => theta g f z j r) w - (χ p (D j) (e r) + χ p (e j) (D r)) := by
    rw [derivative_entry h P hw]
    simp only [derivativeShape,D,G,map_add,add_apply]
    ring
  rw [hh]
  refine (abs_sub ..).trans ((add_le_add (entry_bound h P he m hw i j r)
    ((abs_add_le ..).trans (add_le_add h₁ h₂))).trans ?_)
  linarith only [forcing_nonneg P.cap g k f dt w]

end Curvature.Initial.TrialCurvature
