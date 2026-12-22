import Curvature.Optical.ParallelFrame.Covariant.Frame
import Curvature.Optical.ParallelFrame.Covariant.Maxima
import Curvature.Optical.Hodge.Codazzi.Basic

/-!
# Subtracting the torsion from the rotation coefficient

For `st:fd096-1:frame-covariant`, differentiate each row along
a physical time ray. The time derivative of the torsion cancels,
leaving terms with a factor of the weighted null form.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.BroadFace

open Sharp (X)
open Sharp.Frame (SlabField)
open Tensor (oneFormEquiv)
open SectionCurl.Commutator (read raised timeOne D_time D_const D_apply read_smooth
  T timeVector)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X} {t : ℝ}
    {ξ : SlabField 0 1}

local notation "J" => Time.Domain.closedInterval H.d.lt
local notation "D" => ClosedData.cylinder 0 s X

def coeff (z : ℝ × X) (w : X) (i : Fin 2) := H.γ z w (H.frame z.1 z.2 i)
def row (ξ : SlabField 0 1) (z : ℝ × X) (i : Fin 2) :=
  oneFormEquiv X (ξ z) (H.frame z.1 z.2 i)
def twist (ξ : SlabField 0 1) (z : ℝ × X) (w : X) :=
  H.coeff z w 0 * H.row ξ z 1 - H.coeff z w 1 * H.row ξ z 0

def corrected (z : ℝ × X) (w : X) := H.rotation z w - H.twist H.zeta z w

def remainder (z : ℝ × X) (i : Fin 2) :=
  H.row H.geometry.torsionQ z i - H.row (H.Dt H.zeta) z i

def term (z : ℝ × X) (w : X) (i j : Fin 2) :=
  H.coeff z w i * H.remainder z j -
    bilinear (H.K z) w (H.frame z.1 z.2 i) * H.row H.zeta z j

def RotationLaw : Prop := ∀ t ∈ Icc 0 s, ∀ y w : X,
    HasDerivWithinAt (fun r => H.rotation (r,y) w)
      (H.twist H.geometry.torsionQ (t,y) w) (Icc 0 s) t

theorem D_frame (hz : z ∈ D) (i : Fin 2) :
    SectionCurl.Commutator.D J T (fun q => H.frame q.1 q.2 i) z =
      -(H.A z (H.frame z.1 z.2 i)) := by
  have hd := D_time (z := z) («J» := J) (H.frame_smooth i) hz
  have hh := uniqueDiffOn_Icc H.time.1 _ hz.1
  exact (hd.derivWithin hh).symm.trans ((H.evolution.derivative _ hz.1 z.2 i).derivWithin hh)

theorem coeff_derivative (ht : t ∈ Icc 0 s) (y w : X) (i : Fin 2) :
    HasDerivWithinAt (fun r => H.coeff (r,y) w i)
      (bilinear (H.K (t,y)) w (H.frame t y i)) (Icc 0 s) t := by
  have hz : (t,y) ∈ D := ClosedData.mem ht
  have hg := H.transport.commutator_metric
  have hh := D_time ((hg.smooth.clm_apply (contDiffOn_const (c := w))).clm_apply
    (H.frame_smooth i)) (z := (t,y)) hz
  rw [hg.metric_pair (contDiffOn_const (c := w)) (H.frame_smooth i) hz,
    timeVector,timeVector,D_const,zero_add,H.transport.A_eq hz,H.D_frame hz,
    neg_add_cancel,map_zero,add_zero,H.transport.A_apply (H.on_face hz)] at hh
  exact hh

theorem row_derivative (hξ : Sharp.Frame.Smooth s ξ) (ht : t ∈ Icc 0 s) (y : X) (i : Fin 2) :
    HasDerivWithinAt (fun r => H.row ξ (r,y) i) (H.row (H.Dt ξ) (t,y) i) (Icc 0 s) t := by
  have hz : (t,y) ∈ D := ClosedData.mem ht
  have hc := read_smooth («J» := J) (ξ := ξ) hξ
  have hh := D_time (hc.clm_apply (H.frame_smooth i)) (z := (t,y)) hz
  rw [D_apply _ hz hc (H.frame_smooth i),H.D_frame hz,map_neg,← sub_eq_add_neg] at hh
  unfold row
  rw [H.time_one_eq hξ hz,SectionCurl.Commutator.timeOne_apply,H.transport.A_eq hz]
  exact hh

theorem corrected_derivative (hR : H.RotationLaw) (ht : t ∈ Icc 0 s) (y w : X) :
    HasDerivWithinAt (fun r => H.corrected (r,y) w)
      (H.term (t,y) w 0 1 - H.term (t,y) w 1 0) (Icc 0 s) t := by
  have hb (i j : Fin 2) := (H.coeff_derivative ht y w i).mul
    (H.row_derivative H.smooth_zeta ht y j)
  convert! (hR t ht y w).sub ((hb 0 1).sub (hb 1 0)) using 1
  simp only [twist,term,remainder]
  ring

end Curvature.Optical.BroadFace
