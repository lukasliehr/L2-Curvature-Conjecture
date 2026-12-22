import Curvature.Initial.ShellRound.Words
import Curvature.Initial.ShellRound.Coordinates

/-!
# Linear and bilinear evaluation of the last parameter slots

Differentiate the Cartesian variables after taking the parameter
derivatives. Linear evaluation on a fixed pair of directions
commutes with every Cartesian word. The only sums in this step
are over the two standard parameter directions.
-/

open Filter Metric Set Manifold
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.ShellRound
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Label Plane)
open Local.Rotation (Index)
open RotationCharts (Q coords)
open Strip (Uniform)
open StripSelection (Frame phase)
open SelectedAngular (Seed)
open CutoffData (R)
open InverseJets (Source Target Letter Restricted coordinates arguments xAxis parameterAxis)
open ShellAngular (family)
open OverlapCylinder (shell center)
open Sobolev (axis directional)
open ShellInverse (angle rep)
open CapArea (frame)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {V : Seed} {w : Sphere} {x : Ambient} {j l : ℕ}

open ShellInverse (region open_region)
open ShellAngular (dd)
variable {f : Source → ℝ} {c : Plane} {K : ℝ} (h : ChartBound f x c j K)
    (hf : ContDiffOn ℝ ∞ f region) (hz : (x,c) ∈ region)

def slot (f : Source → ℝ) (c : Plane) (y : Ambient) := fderiv ℝ f (y,c)
def slots (f : Source → ℝ) (c : Plane) (y : Ambient) := dd f (y,c)

include hf

theorem smooth_slot (hc : c ∈ ball (0:Plane) 1) :
    ContDiffOn ℝ ∞ (slot f c) (ball (0:Ambient) (7/4:ℝ)) :=
  (hf.fderiv_of_isOpen open_region (m := ∞) (by simp)).comp
    (contDiffOn_id.prodMk contDiffOn_const) fun _ hy => ⟨hy,hc⟩

theorem smooth_slots (hc : c ∈ ball (0:Plane) 1) :
    ContDiffOn ℝ ∞ (slots f c) (ball (0:Ambient) (7/4:ℝ)) :=
  ((hf.fderiv_of_isOpen open_region (m := ∞) (by simp)).fderiv_of_isOpen open_region
    (m := ∞) (by simp)).comp
      (contDiffOn_id.prodMk contDiffOn_const) fun _ hy => ⟨hy,hc⟩

include hz

theorem slot_eval (b : Fin j → Fin 3) (v : Plane) :
    directional (axes b) (fun y => fderiv ℝ f (y,c) (0,v)) x =
      directional (axes b) (slot f c) x (0,v) :=
  derivative_post isOpen_ball (smooth_slot hf hz.2)
    (ContinuousLinearMap.apply ℝ ℝ ((0,v) : Source)) (axes b) hz.1

theorem slots_eval (b : Fin j → Fin 3) (v u : Plane) :
    directional (axes b) (fun y => dd f (y,c) (0,v) (0,u)) x =
      directional (axes b) (slots f c) x (0,v) (0,u) :=
  derivative_post isOpen_ball (smooth_slots hf hz.2)
    ((ContinuousLinearMap.apply ℝ ℝ ((0,u) : Source)).comp
      (ContinuousLinearMap.apply ℝ (Source →L[ℝ] ℝ) ((0,v) : Source))) (axes b) hz.1

include h

theorem ChartBound.axis_one (b : Fin j → Fin 3) (i : Fin 2) :
    |directional (axes b) (slot f c) x (0,axis i)| ≤ K := by
  rw [← slot_eval hf hz]
  exact h.word_bound hf hz b [i] (by simp)

theorem ChartBound.axis_two (b : Fin j → Fin 3) (i k : Fin 2) :
    |directional (axes b) (slots f c) x (0,axis i) (0,axis k)| ≤ K := by
  have he : (fun y => dd f (y,c) (0,axis i) (0,axis k)) =ᶠ[𝓝 x]
      (fun y => directional ([i,k].map parameterAxis) f (y,c)) := by
    filter_upwards [isOpen_ball.mem_nhds hz.1] with y hy
    exact (ShellAngular.derivative (hf.contDiffAt
      (open_region.mem_nhds (show (y,c) ∈ region from ⟨hy,hz.2⟩)))
        (0,axis i) (0,axis k)).symm
  rw [← slots_eval hf hz,(derivative_congr he (axes b)).eq_of_nhds]
  exact h.word_bound hf hz b [i,k] (by simp)

omit h hf hz in
private theorem contract (T : Source →L[ℝ] ℝ) {v : Plane} (hv : ‖v‖ ≤ scale)
    (ht : ∀ i : Fin 2, |T (0,axis i)| ≤ K) :
    |T (0,v)| ≤ 2 * scale * K := by
  let L := T.comp (ContinuousLinearMap.inr ℝ Ambient Plane)
  have he : T (0,v) = ∑ i, v i * T (0,axis i) := by
    have hh := congrArg L (Sobolev.sum_coord_axis v)
    simp only [map_sum,map_smul,smul_eq_mul] at hh
    exact hh.symm
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ => scale * K) fun i _ => ?_).trans_eq ?_)
  · rw [abs_mul]
    exact mul_le_mul ((PiLp.norm_apply_le v i).trans hv) (ht i) (abs_nonneg _)
      (zero_le_one.trans scale_one)
  simp
  ring

theorem ChartBound.one_slot (b : Fin j → Fin 3) {v : Plane} (hv : ‖v‖ ≤ scale) :
    |directional (axes b) (fun y => fderiv ℝ f (y,c) (0,v)) x| ≤ 2 * scale * K := by
  rw [slot_eval hf hz]
  exact contract _ hv (h.axis_one hf hz b)

theorem ChartBound.two_slots (b : Fin j → Fin 3) {v u : Plane}
    (hv : ‖v‖ ≤ scale) (hu : ‖u‖ ≤ scale) :
    |directional (axes b) (fun y => dd f (y,c) (0,v) (0,u)) x| ≤
      2 * scale * (2 * scale * K) := by
  rw [slots_eval hf hz]
  refine contract _ hu fun k => ?_
  exact contract ((directional (axes b) (slots f c) x).flip (0,axis k)) hv
    (fun i => h.axis_two hf hz b i k)

end Curvature.Initial.ShellRound
