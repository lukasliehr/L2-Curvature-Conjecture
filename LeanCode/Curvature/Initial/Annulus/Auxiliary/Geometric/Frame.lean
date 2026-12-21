import Curvature.Initial.Annulus.Auxiliary.Geometric.Basic

/-!
# From coordinate bounds to lengths in the metric frame

For `st:initial-defects:aux`, expand each of the two or three
covariant slots in the Cartesian basis. Each frame vector has
Euclidean length at most two under the common ellipticity bound.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary.Geometric
open Parabolic.Graph (Field Ambient)
open Parabolic.Continuation (Data)
open Continuity (frame norm₂ norm₃)
open Sobolev (axis)
set_option maxHeartbeats 450000

variable {B : ℝ} {v u w : Ambient}

private theorem linear (F : Ambient →L[ℝ] ℝ) (hb : ∀ i, |F (axis i)| ≤ B) (hv : ‖v‖ ≤ 2) :
    |F v| ≤ 6 * B := by
  have he : F v = ∑ i, v i * F (axis i) := by
    simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg F (Sobolev.sum_coord_axis v)).symm
  rw [he]
  refine (sum3 (M := 2*B) fun i => ?_).trans_eq (by ring)
  rw [abs_mul]
  exact mul_le_mul ((PiLp.norm_apply_le v i).trans hv) (hb i) (abs_nonneg _) (by norm_num)

private theorem multi {n : ℕ} (T : Ambient [×n+1]→L[ℝ] ℝ) (a : Fin n → Ambient)
    (hb : ∀ i, |T (Fin.cons (axis i) a)| ≤ B) (hv : ‖v‖ ≤ 2) :
    |T (Fin.cons v a)| ≤ 6 * B :=
  linear ((ContinuousMultilinearMap.apply ℝ _ ℝ a).comp T.curryLeft) hb hv

private theorem three (T : Ambient [×3]→L[ℝ] ℝ)
    (hb : ∀ i j k, |T ![axis i,axis j,axis k]| ≤ B)
    (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2) :
    |T ![u,v,w]| ≤ 216*B := by
  have he (a b c : Ambient) : T ![a,b,c] =
      T (Fin.cons a (Fin.cons b (Fin.cons c (Fin.elim0 : Fin 0 → Ambient)))) := by
    congr 1
  simp_rw [he] at hb ⊢
  refine (multi T _ (B := 6*(6*B)) (fun i => ?_) hu).trans_eq (by ring)
  refine multi (T.curryLeft (axis i)) _ (fun j => ?_) hv
  exact multi ((T.curryLeft (axis i)).curryLeft (axis j)) Fin.elim0 (hb i j) hw

variable {g k : Field} (h : Data 1 (1/2) 2 g k)
include h

theorem two_bound (x : Ambient) (T : Chart.Form Ambient) (hB : 0 ≤ B)
    (hb : ∀ i j, |T (axis i) (axis j)| ≤ B) :
    norm₂ (g x) (fun u v => T u v) ≤ 108*B := by
  have he (i j) : |T (frame (g x) i) (frame (g x) j)| ≤ 36*B :=
    (linear (T.flip (frame (g x) j))
      (fun a => linear (T (axis a)) (hb a) (frame_le h x j))
      (frame_le h x i)).trans_eq (by ring)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,le_trans (b := ∑ _ : Fin 3, ∑ _ : Fin 3, (36*B)^2) ?_ ?_⟩
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he i j) 2
  · simp
    nlinarith [sq_nonneg B]

theorem three_bound (x : Ambient) (T : Ambient [×3]→L[ℝ] ℝ) (hB : 0 ≤ B)
    (hb : ∀ i j l, |T ![axis i,axis j,axis l]| ≤ B) :
    norm₃ (g x) (fun u v w => T ![u,v,w]) ≤ 1296*B := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,le_trans (b := ∑ _ : Fin 3, ∑ _ : Fin 3, ∑ _ : Fin 3, (216*B)^2) ?_ ?_⟩
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun l _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (three T hb (frame_le h x i) (frame_le h x j) (frame_le h x l)) 2
  · simp
    nlinarith [sq_nonneg B]

end Curvature.Initial.Annulus.Auxiliary.Geometric
