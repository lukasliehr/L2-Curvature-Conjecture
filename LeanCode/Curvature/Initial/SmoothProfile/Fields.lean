import Curvature.Initial.SmoothProfile.Components

/-!
# Smooth fields of the plus phase

All angular derivatives use the radial extension at a fixed
direction. A fixed tangent slot remains constant when taking
the spatial derivative.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open CapArea (frame)
open Bounds (State)
open PacketInput (Parameters Input Word)
open Optical.NormalData (plus)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open AngularChain (d)
open Cap.Outer (smooth_lift lift opened mem)
open Elliptic.CZ (matrixArray)
local notation "A" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

theorem angular_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space × Sphere → E} (hf : ContMDiff A 𝓘(ℝ,E) ∞ f)
    (w : Sphere) (v : planeAt w) : ContDiff ℝ ∞ (fun x => d (fun z => f (x,z)) w v) := by
  have hh := smooth_lift hf
  let V := ((0:Space),v.val)
  have he : (fun x => d (fun z => f (x,z)) w v) =
      fun x => fderiv ℝ (lift f) (x,w.val) V := by
    funext x
    have hd := (hh.contDiffAt (opened.mem_nhds (mem x w))).differentiableAt (by simp)
    exact DFunLike.congr_fun
      (hd.hasFDerivAt.comp w.val (hasFDerivAt_prodMk_right (𝕜 := ℝ) x w.val)).fderiv v.val
  rw [he]
  exact ((hh.fderiv_of_isOpen opened (m := ∞) (by simp)).clm_apply contDiffOn_const).comp_contDiff
    (contDiff_id.prodMk contDiff_const) fun x => mem x w

variable {P : Parameters} {ε : ℝ} (D : Input P ε) (w : Sphere) (x : Space)

def Z := D.prepared.state plus (x,w)
def Y (i : Fin 2) := d (fun z => Z D z x) w (frame w i)
def Y₀ (i : Fin 2) := d State.flat w (frame w i)

theorem Z_mem : Z D w x ∈ State.B := D.state_mem plus w x

theorem Z_spatial : ContDiff ℝ ∞ (Z D w) :=
  ((D.state_smooth plus).comp (contMDiff_id.prodMk contMDiff_const)).contDiff

theorem Z_angular : ContMDiff (𝓡 2) 𝓘(ℝ,State) ∞ (fun z => Z D z x) :=
  (D.state_smooth plus).comp (contMDiff_const.prodMk contMDiff_id)

theorem Y_spatial (i : Fin 2) : ContDiff ℝ ∞ (fun y => Y D w y i) :=
  angular_smooth (D.state_smooth plus) w (frame w i)

theorem flat_smooth : ContMDiff (𝓡 2) 𝓘(ℝ,State) ∞ State.flat :=
  State.coords.symm.contDiff.contMDiff.comp
    (((contMDiff_coe_sphere (n := 2)).prodMk_space contMDiff_const).prodMk_space
      (contMDiff_const.prodMk_space (contMDiff_coe_sphere (n := 2))))

theorem direction_Z : direction (Z D w x) = w.val := rfl
theorem metric_Z : metric (Z D w x) = D.metricError x + matrixArray 1 := by
  change matrixArray (D.g x) = matrixArray (D.g x - 1) + matrixArray 1
  rw [show matrixArray (D.g x - 1) = matrixArray (D.g x) - matrixArray 1 from rfl,sub_add_cancel]

theorem lapse_Z : lapse (Z D w x) = D.graph.a w x := (D.prepared.plus_fields w x).1
theorem normal_Z : normal (Z D w x) = D.graph.N w x := (D.prepared.plus_fields w x).2

theorem normal_error : normal (Z D w x) = D.normalError w x + w.val := by
  rw [normal_Z,PacketInput.Base.normalError,sub_add_cancel]

theorem normal_regular : ContMDiff A 𝓘(ℝ,Space) ∞ (fun z : Space × Sphere => D.graph.N z.2 z.1) := by
  have he : (fun z : Space × Sphere => D.graph.N z.2 z.1) = normal ∘ D.prepared.state plus :=
    funext fun _ => (normal_Z D _ _).symm
  rw [he]
  exact normal.contDiff.contMDiff.comp (D.state_smooth plus)

theorem lapse_regular : ContMDiff A 𝓘(ℝ,ℝ) ∞ (fun z : Space × Sphere => D.graph.a z.2 z.1) := by
  have he : (fun z : Space × Sphere => D.graph.a z.2 z.1) = lapse ∘ D.prepared.state plus :=
    funext fun _ => (lapse_Z D _ _).symm
  rw [he]
  exact lapse.contDiff.contMDiff.comp (D.state_smooth plus)

theorem normal_error_regular :
    ContMDiff A 𝓘(ℝ,Space) ∞ (fun z : Space × Sphere => D.normalError z.2 z.1) :=
  (normal_regular D).sub ((contMDiff_coe_sphere (n := 2)).comp contMDiff_snd)

theorem normal_error_smooth : ContDiff ℝ ∞ (D.normalError w) :=
  ((normal_error_regular D).comp (contMDiff_id.prodMk contMDiff_const)).contDiff

theorem lapse_smooth : ContDiff ℝ ∞ (D.graph.a w) :=
  ((lapse_regular D).comp (contMDiff_id.prodMk contMDiff_const)).contDiff

theorem normal_error_off (hx : 3/2 ≤ ‖x‖) : D.normalError w x = 0 := by
  rw [PacketInput.Base.normalError,← normal_Z,Z,D.prepared.state_exterior plus w hx]
  exact sub_self _

theorem lapse_off (hx : 3/2 ≤ ‖x‖) : D.graph.a w x = 1 := by
  rw [← lapse_Z,Z,D.prepared.state_exterior plus w hx]
  rfl

theorem metric_error_off (hx : 3/2 ≤ ‖x‖) : D.metricError x = 0 := by
  simp [PacketInput.Base.metricError,D.flat x hx]
  rfl

theorem metric_error_smooth : ContDiff ℝ ∞ D.metricError := by
  let w : Sphere := ⟨Sobolev.axis (0 : Fin 3),mem_sphere_zero_iff_norm.mpr (Sobolev.norm_axis _)⟩
  have he : D.metricError = fun x => metric (Z D w x) - matrixArray 1 := by
    funext x
    rw [metric_Z,add_sub_cancel_right]
  rw [he]
  exact (metric.contDiff.comp (Z_spatial D w)).sub contDiff_const

end Curvature.Initial.SmoothProfile
