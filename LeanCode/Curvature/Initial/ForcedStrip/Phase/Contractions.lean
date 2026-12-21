import Curvature.Initial.ForcedStrip.Phase.Basic
import Curvature.Initial.Continuity.Frame

/-!
# The scalar and one-form defects in the metric frame

Definition 49.5 (`st:initial-angular:setting`), part (S1).
The first two slots of the differentiated second form are
contracted against the same inverse square root as in its norm.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip

open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Mat form field)
open Continuity (frame invRoot invRoot_sq invRoot_pos)
open Sobolev (axis sum_coord_axis)

variable {G : Mat 3} (hp : G.PosDef)
include hp

theorem frame_gram (i j : Fin 3) : (∑ a, frame G a i * frame G a j) = G⁻¹ i j := by
  have he (a i : Fin 3) : frame G a i = invRoot G i a := by
    change (invRoot G *ᵥ (axis a).ofLp) i = _
    simp [Matrix.mulVec,dotProduct,axis]
  have hs := Matrix.isHermitian_iff_isSymm.mp (invRoot_pos hp).isHermitian
  have hh : invRoot G * (invRoot G)ᵀ = G⁻¹ := by rw [hs.eq,← sq,invRoot_sq hp]
  simp only [he]
  exact congrArg (fun A : Mat 3 => A i j) hh

private theorem contract (T : Ambient → Ambient → ℝ)
    (ht : ∀ u v, T u v = ∑ i, ∑ j, u i * (v j * T (axis i) (axis j))) :
    (∑ a, T (frame G a) (frame G a)) =
      ∑ i, ∑ j, G⁻¹ i j * T (axis i) (axis j) := by
  conv_lhs => arg 2; ext a; rw [ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [← mul_assoc,← Finset.sum_mul,frame_gram hp]

theorem frame_product (L M : Ambient →L[ℝ] ℝ) :
    (∑ a, L (frame G a) * M (frame G a)) =
      ∑ i, ∑ j, G⁻¹ i j * (L (axis i) * M (axis j)) := by
  apply contract hp (fun u v => L u * M v)
  intro u v
  conv_lhs => rw [← sum_coord_axis u,← sum_coord_axis v]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem frame_form (T : Chart.Form Ambient) :
    (∑ a, T (frame G a) (frame G a)) =
      ∑ i, ∑ j, G⁻¹ i j * T (axis i) (axis j) := by
  apply contract hp (fun u v => T u v)
  intro u v
  conv_lhs => rw [← sum_coord_axis u,← sum_coord_axis v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem frame_derivative (T : Ambient [×3]→L[ℝ] ℝ) (v : Ambient) :
    (∑ a, T ![frame G a,frame G a,v]) =
      ∑ i, ∑ j, G⁻¹ i j * T ![axis i,axis j,v] := by
  apply contract hp (fun u w => T ![u,w,v])
  intro u w
  have he (i j : Ambient) : T ![i,j,v] = ((T.curryLeft i).curryLeft j) ![v] := rfl
  have ha (j : Ambient) : T ![u,j,v] = ∑ i, u i * T ![axis i,j,v] := by
    let L := (ContinuousMultilinearMap.apply ℝ _ ℝ ![j,v]).comp T.curryLeft
    change L u = ∑ i, u i * L (axis i)
    simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg L (sum_coord_axis u)).symm
  rw [ha]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  apply congrArg (u i * ·)
  let L := (ContinuousMultilinearMap.apply ℝ _ ℝ ![v]).comp (T.curryLeft (axis i)).curryLeft
  simp_rw [he]
  exact (show L w = ∑ j, w j * L (axis j) by
    simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg L (sum_coord_axis w)).symm)

end Curvature.Initial.ForcedStrip
