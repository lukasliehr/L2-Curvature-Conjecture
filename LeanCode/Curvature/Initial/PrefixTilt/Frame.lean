import Curvature.Initial.PrefixTilt.SecondBound
import Curvature.Initial.FirstOrder.Tensor.Partial

/-!
# Comparing Cartesian inputs with the orthonormal slots

For `st:PI-regx:forced-strip:tilt`, expand linear maps at a
point using the metric frame resolution. Apply the result once
or twice according to the number of input slots of a derivative.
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
open Sobolev (axis)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

open Continuity (frame length)
open Propagation (normalDerivative)

theorem euclidean (m : GraphMeasures.Data b g f dt) (x v : Ambient) :
    ‖v‖ ≤ √2 * length (g x) v := by
  have hh := (m.bounds x v).1
  apply le_of_sq_le_sq _ (show (0:ℝ) ≤ √2 * length (g x) v from mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),length,
    Real.sq_sqrt ((mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (sq_nonneg _)).trans hh)]
  linarith

theorem norm_le (m : GraphMeasures.Data b g f dt) (x v : Ambient) :
    ‖v‖ ≤ 2 * length (g x) v :=
  (euclidean m x v).trans (mul_le_mul_of_nonneg_right
    (by rw [Real.sqrt_le_iff]; norm_num) (Real.sqrt_nonneg _))

theorem length_le (m : GraphMeasures.Data b g f dt) (x v : Ambient) :
    length (g x) v ≤ 2 * ‖v‖ :=
  Real.sqrt_le_iff.mpr ⟨by positivity,((m.bounds x v).2).trans (by nlinarith [sq_nonneg ‖v‖])⟩

theorem frame_le (m : GraphMeasures.Data b g f dt) (x : Ambient) (i : Fin 3) :
    ‖frame (g x) i‖ ≤ 2 := by
  refine (norm_le m x _).trans_eq ?_
  rw [length,frame,Continuity.frame_pairing (m.definite x),real_inner_self_eq_norm_sq,
    Sobolev.norm_axis,one_pow,Real.sqrt_one,mul_one]

theorem column_le (V : Ambient) : ‖V‖ ≤ ∑ j, |V j| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun j => |V j|) (fun _ _ => abs_nonneg _)

theorem sum3_le {F : Fin 3 → ℝ} {a : ℝ} (h : ∀ i, F i ≤ a) : ∑ i, F i ≤ 3*a :=
  (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans_eq (by simp)

theorem christ_le (m : GraphMeasures.Data b g f dt) (x v z : Ambient) :
    ‖Chart.christoffel (field g) x v z‖ ≤ 243 * partialLength g x * ‖v‖ * ‖z‖ := by
  refine (column_le _).trans ?_
  have hi (i : Fin 3) : |Chart.christoffel (field g) x v z i| ≤
      3 * (‖z‖ * (27 * ‖v‖ * partialLength g x)) := by
    let A := (EuclideanSpace.proj (𝕜 := ℝ) i).comp (Chart.christoffel (field g) x v)
    change |A z| ≤ _
    conv_lhs => rw [← Sobolev.sum_coord_axis z]
    rw [map_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (sum3_le fun j => ?_)
    rw [map_smul,smul_eq_mul,abs_mul]
    exact mul_le_mul (PiLp.norm_apply_le z j)
      (FirstOrder.Tensor.gamma_bound m x v i j) (abs_nonneg _) (norm_nonneg _)
  exact (sum3_le hi).trans_eq (by ring)

namespace Model
variable (h : GraphExtension.Chart g k b c (plus f))
    (m : GraphMeasures.Data b g f dt) (P : Prefix b f dt)
include h m

theorem from_frame {B : ℝ} (x : Ambient) (V : Ambient →L[ℝ] Ambient)
    (hV : ∀ j, ‖V (frame (g x) j)‖ ≤ B) (v : Ambient) :
    ‖V v‖ ≤ 6 * B * ‖v‖ := by
  have hc (i : Fin 3) : ‖form (g x) (frame (g x) i) v‖ ≤ 2 * ‖v‖ := by
    rw [RicciCoordinates.form_symm (h.prepared.metric_symm x)]
    refine le_trans ?_ (length_le m x v)
    apply le_of_sq_le_sq _ (show 0 ≤ length (g x) v from Real.sqrt_nonneg _)
    rw [Real.norm_eq_abs,sq_abs,parseval h]
    exact Finset.single_le_sum (f := fun j => form (g x) v (frame (g x) j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  conv_lhs => rw [← Continuity.frame_resolution (m.definite x) v]
  rw [map_sum]
  refine (norm_sum_le ..).trans ((sum3_le (a := 2 * ‖v‖ * B) fun i => ?_).trans_eq (by ring))
  rw [map_smul,norm_smul]
  exact mul_le_mul (hc i) (hV i) (norm_nonneg _) (by positivity)

theorem first_apply (hw : w ∈ box b) (v : Ambient) :
    ‖normalDerivative c g (plus f) (Φ f w) v‖ ≤ 12 * firstLength P.cap g f dt w * ‖v‖ := by
  have hv (j : Fin 3) : ‖normalDerivative c g (plus f) (Φ f w) (frame (g (Φ f w)) j)‖ ≤
      2 * firstLength P.cap g f dt w := by
    rw [first_at h P hw]
    refine (norm_le m (Φ f w) _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i =>
      length (g (Φ f w)) (SpatialBounds.firstN P.cap g f dt w (frame (g (Φ f w)) i)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  exact (from_frame h m (Φ f w) _ hv v).trans_eq (by ring)

theorem second_apply (hw : w ∈ box b) (v z : Ambient) :
    ‖two c g (plus f) (Φ f w) v z‖ ≤ 72 * secondLength P.cap g f dt w * ‖v‖ * ‖z‖ := by
  let x := Φ f w
  let Γ := Chart.christoffel (field g) x
  let L := normalDerivative c g (plus f)
  let A (a : Ambient) := fderiv ℝ L x a + (Γ a).comp (L x) - (L x).comp (Γ a)
  let B := (fderiv ℝ L x).flip z + Γ.flip (L x z) - (L x).comp (Γ.flip z)
  let e := frame (g x)
  let r := secondLength P.cap g f dt w
  have hi (i j : Fin 3) : ‖A (e i) (e j)‖ ≤ 2 * r := by
    change ‖two c g (plus f) (Φ f w) (e i) (e j)‖ ≤ _
    rw [← second_at h P hw]
    refine (norm_le m x _).trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by norm_num))
    let F := fun l k => length (g x) (SpatialBounds.secondN P.cap g f dt w (e l) (e k)) ^ 2
    exact (Finset.single_le_sum (f := F i) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l => ∑ k, F l k)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hb (i : Fin 3) : ‖B (e i)‖ ≤ 6 * (2*r) * ‖z‖ := from_frame h m x (A (e i)) (hi i) z
  exact (from_frame h m x B hb v).trans_eq (by change _ = 72 * r * ‖v‖ * ‖z‖; ring)

end Model
end Curvature.Initial.PrefixTilt
