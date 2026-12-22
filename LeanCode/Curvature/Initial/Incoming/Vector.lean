import Curvature.Initial.Incoming.Transfer
import Curvature.Initial.LapseRecovery.Vector
import Curvature.Initial.Continuity.Flat.Agreement
import Curvature.Initial.Double.Metric

/-!
# The incoming trace of the tangential lapse gradient

Use the ambient covector obtained by lowering the vector on
the open extended graph. Metric compatibility identifies its
covariant derivative on the closed slab, including both faces.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Incoming
open Parabolic.Graph (Field Label Ambient Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength)
open SpatialBounds (vLength DqLength DvLength D2aLength thetaSize v)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open GraphExtension (plus)
open FirstOrder (tensorCost)
open FirstOrder.Tensor (entry derivSize)
open Slots (oneField Covector)
open LapseRecovery (vector)

def lower (g : Field) (V : Ambient → Ambient) (x : Ambient) : Covector :=
  field g x (V x)

theorem lower_derivative {b : ℝ} {g : Field} {f dt : Label → ℝ}
    (h : GraphMeasures.Data b g f dt) {V : Ambient → Ambient} {x : Ambient}
    (hv : DifferentiableAt ℝ V x) (Y Z : Ambient) :
    Chart.oneFormD (field g) (lower g V) x Y Z =
      field g x (Continuity.derivative g V x Y) Z := by
  let M : Double.Metric := ⟨univ,g,isOpen_univ,
    (h.metric.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn,
    fun x _ => h.definite x⟩
  have hd : DifferentiableAt ℝ (field g) x := M.dot_diff (mem_univ _)
  rw [Chart.oneFormD_apply,show lower g V = fun y => field g y (V y) from rfl,(hd.hasFDerivAt.clm_apply hv.hasFDerivAt).fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  have he : fderiv ℝ (field g) x Y (V x) Z =
      field g x (Chart.christoffel (field g) x Y (V x)) Z +
      field g x (V x) (Chart.christoffel (field g) x Y Z) :=
    M.compatible (mem_univ _) _ _ _
  rw [he,Continuity.derivative,map_add,add_apply]
  ring

variable {C ε b : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : NormalizedPrefix C ε g₀ k₀ Q u b)
local notation "g" => (rotate Q g₀)
local notation "k" => (rotate Q k₀)
local notation "f" => u.solution.f
local notation "dt" => u.solution.dt
local notation "a" => H.prefix.cap
include H

theorem collar : Continuity.Flat.Collar g k f dt :=
  Continuity.Flat.collar u H.rotated.local_data
    ((WithTop.coe_le_coe.mpr H.interval.1).trans_lt H.before)

theorem initial (y : Plane) : ((-2:ℝ),y) ∈ box b := ⟨left_mem_Icc.mpr H.time.1,trivial⟩

theorem vector_zero (y : Plane) : SpatialBounds.vSharp a g f dt (-2,y) = 0 := by
  have hc := H.interval.1.trans H.prefix.le_cap
  have hy : ((-2:ℝ),y) ∈ box (-1) := ⟨left_mem_Icc.mpr (by norm_num),trivial⟩
  rw [SpatialBounds.vSharp,(collar H).grad_zero hc hy,Continuity.Na,
    Continuity.Flat.cartesian_const hc hy (fun _ hw => (collar H).unit_lapse hw),zero_smul,sub_zero]

theorem vector_trace (hd : bulk b g f 2 (DvLength a g f dt) < ⊤) :
    Control b g f (vLength a g f dt)
      (fun i : FirstOrder.Tensor.Slot 1 0 1 => fun w => v a g f dt w (axis (i.2.2 0)))
      (ENNReal.ofReal (tensorCost 1 0 1 C) * bulk b g f 2 (DvLength a g f dt)) := by
  obtain ⟨c,_,_,h,he⟩ := PrefixTilt.extension H
  let V := vector c g (plus f)
  let A := lower g V
  have hv (x) (hx : x ∈ region b f) : ContDiffAt ℝ (∞:ℕ∞ω) V x := by
    obtain ⟨w,hw,rfl⟩ := hx
    exact (LapseRecovery.smooth_vector h).contDiffAt (h.open_U.mem_nhds (h.maps_original hw))
  have hg : ContDiff ℝ (∞:ℕ∞ω) (field g) :=
    contDiffOn_univ.mp (RicciCoordinates.field_regular H.measures.metric.contDiffOn)
  have hA (x) (hx : x ∈ region b f) : ContDiffAt ℝ (∞:ℕ∞ω) A x :=
    hg.contDiffAt.clm_apply (hv x hx)
  have ha (w) (hw : w ∈ box b) : V (Φ f w) = SpatialBounds.vSharp a g f dt w :=
    (LapseRecovery.vector_eq h H.prefix he hw).symm
  refine transfer H (oneField A) (Slots.smooth_one hA) ?_ ?_ ?_ ?_ hd
  · intro w hw
    change FirstOrder.Tensor.length (g (Φ f w)) (Slots.one (field g (Φ f w) (V (Φ f w)))) = _
    rw [Slots.length_one,field,Slots.lower_length (H.measures.definite _),ha w hw]
    rfl
  · intro w hw
    have hx : Φ f w ∈ region b f := mem_image_of_mem _ hw
    rw [Slots.deriv_one H.measures hx ((hA _ hx).differentiableAt (by simp)),DvLength]
    apply congrArg (Continuity.norm₂ _)
    funext Y Z
    rw [SpatialBounds.Dv,LapseRecovery.cov_vector_eq h H.prefix he hw]
    exact lower_derivative H.measures ((hv _ hx).differentiableAt (by simp)) Y Z
  · intro i w hw
    change field g (Φ f w) (V (Φ f w)) (axis (i.2.2 0)) = _
    rw [ha w hw]
    rfl
  intro i y
  change field g (Φ f (-2,y)) (V (Φ f (-2,y))) (axis (i.2.2 0)) = _
  rw [ha _ (initial H y),vector_zero H,map_zero,zero_apply]

theorem trace_v (hd : bulk b g f 2 (DvLength a g f dt) < ⊤) :
    leafSup b g f 4 (vLength a g f dt) + bulk b g f 6 (vLength a g f dt) ≤
      ENNReal.ofReal (tensorCost 1 0 1 C) * bulk b g f 2 (DvLength a g f dt) :=
  (vector_trace H hd).joint

end Curvature.Initial.Incoming
