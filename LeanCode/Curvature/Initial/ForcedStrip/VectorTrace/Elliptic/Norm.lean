import Curvature.Initial.ForcedStrip.VectorTrace.Basic
import Curvature.Initial.ForcedStrip.LapseMultipliers.Split
import Curvature.Calculus.FiniteSchwarz

/-!
# Vector and covariant slot lengths on a single graph

For Proposition 49.20 (`st:initial-angular:vector-trace-prop`), use the
same inverse square root as in the angular tensor norms. Raising the
last slot preserves the Hilbert length in that metric.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace.Elliptic

open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form Mat form_symm)
open Continuity (length frame invRoot frame_resolution)
open Sobolev (sum_coord_axis axis)
open LapseMultipliers (length_sq)

variable {CL ε : ℝ} {g k : Field} {G : Mat 3}
set_option maxHeartbeats 480000

theorem norm_le_length (h : S1 CL ε g k) (x u : Ambient) : ‖u‖ ≤ 2 * length (g x) u := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (show 0 ≤ length (g x) u from Real.sqrt_nonneg _))
  rw [mul_pow,length_sq (h.data.positive x)]
  nlinarith only [(h.elliptic x u).1,sq_nonneg ‖u‖]

theorem length_le_norm (h : S1 CL ε g k) (x u : Ambient) : length (g x) u ≤ 2 * ‖u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,length_sq (h.data.positive x)]
  nlinarith only [(h.elliptic x u).2,sq_nonneg ‖u‖]

variable (hp : G.PosDef)
include hp

theorem frame_sq (u : Ambient) :
    (∑ i, form G u (frame G i) ^ 2) = length G u ^ 2 := by
  have he := congrArg (form G u) (frame_resolution hp u)
  simp only [map_sum,map_smul,smul_eq_mul,form_symm
    (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian) (frame G _) u] at he
  rw [length_sq hp]
  simpa only [sq] using he

theorem linear_le (L : Ambient →L[ℝ] ℝ) (u : Ambient) :
    |L u| ≤ √(∑ i, L (frame G i) ^ 2) * length G u := by
  have he := congrArg L (frame_resolution hp u)
  simp only [map_sum,map_smul,smul_eq_mul,form_symm
    (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian) (frame G _) u] at he
  rw [← he,mul_comm]
  have h := array_cauchy (fun i => form G u (frame G i)) (fun i => L (frame G i))
  rwa [frame_sq hp,Real.sqrt_sq (show 0 ≤ length G u from Real.sqrt_nonneg _)] at h

theorem form_le (u v : Ambient) : |form G u v| ≤ length G u * length G v := by
  have h := linear_le hp (form G u) v
  rwa [frame_sq hp,Real.sqrt_sq (show 0 ≤ length G u from Real.sqrt_nonneg _)] at h

private theorem frame_entry (i j : Fin 3) : frame G i j = invRoot G i j := by
  have hs := Matrix.isHermitian_iff_isSymm.mp (Continuity.invRoot_pos hp).isHermitian
  change (Matrix.mulVec (invRoot G) (axis i).ofLp) j = _
  simpa [Matrix.mulVec,dotProduct,axis] using hs.apply i j

private def oneSlot : Fin 3 ≃ Slot 0 1 where
  toFun i := (Fin.elim0,![i])
  invFun I := I.2 0
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) (funext fun i => by fin_cases i; rfl)

private def twoSlot : Fin 3 × Fin 3 ≃ Slot 0 2 where
  toFun i := (Fin.elim0,![i.1,i.2])
  invFun I := (I.2 0,I.2 1)
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) (funext fun i => by fin_cases i <;> rfl)

theorem covOne_sq (m : AmbientTensor 0 1) :
    Norms.length G m ^ 2 = ∑ i, covOne m (frame G i) ^ 2 := by
  rw [Norms.length,EuclideanSpace.real_norm_sq_eq,← oneSlot.sum_comp]
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  rw [Norms.change_apply,← oneSlot.sum_comp]
  conv_rhs => rw [← sum_coord_axis (frame G i)]
  simp [Norms.matrix_apply,oneSlot,map_sum,map_smul,covOne_axis,frame_entry hp]

theorem covOne_le (m : AmbientTensor 0 1) (u : Ambient) :
    |covOne m u| ≤ Norms.length G m * length G u := by
  have h := linear_le hp (covOne m) u
  rwa [← covOne_sq hp,Real.sqrt_sq (Norms.length_nonneg _ _)] at h

theorem covTwo_sq (A : AmbientTensor 0 2) :
    Norms.length G A ^ 2 = ∑ i, length G (sharp G A (frame G i)) ^ 2 := by
  rw [Norms.length,EuclideanSpace.real_norm_sq_eq,← twoSlot.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← frame_sq hp]
  refine Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) ?_
  rw [Norms.change_apply,← twoSlot.sum_comp,Fintype.sum_prod_type,sharp_pair hp]
  conv_rhs => rw [← sum_coord_axis (frame G i),← sum_coord_axis (frame G j)]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,covTwo_axis,frame_entry hp]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [Norms.matrix_apply,twoSlot,Fin.prod_univ_two]
  ring

theorem covTwo_le (A : AmbientTensor 0 2) (u v : Ambient) :
    |covTwo A u v| ≤ Norms.length G A * length G u * length G v := by
  have h : (∑ i, (covTwo A).flip v (frame G i) ^ 2) ≤
      (Norms.length G A * length G v) ^ 2 := by
    rw [mul_pow,covTwo_sq hp,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := form_le hp (sharp G A (frame G i)) v
    rw [sharp_pair hp] at h
    simpa only [sq_abs,mul_pow] using! pow_le_pow_left₀ (abs_nonneg _) h 2
  exact (linear_le hp ((covTwo A).flip v) u).trans
    ((mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr
      ⟨mul_nonneg (Norms.length_nonneg _ _) (Real.sqrt_nonneg _),h⟩)
        (show 0 ≤ length G u from Real.sqrt_nonneg _)).trans_eq (mul_right_comm _ _ _))

theorem sharp_le (A : AmbientTensor 0 2) (u : Ambient) :
    length G (sharp G A u) ≤ Norms.length G A * length G u := by
  have hn : 0 ≤ length G (sharp G A u) := Real.sqrt_nonneg _
  rcases hn.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (Norms.length_nonneg _ _) (Real.sqrt_nonneg _)
  apply le_of_mul_le_mul_right _ h
  rw [← sq,length_sq hp,sharp_pair hp]
  exact (le_abs_self _).trans (covTwo_le hp _ _ _)

end Curvature.Initial.ForcedStrip.VectorTrace.Elliptic
