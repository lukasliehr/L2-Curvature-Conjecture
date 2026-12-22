import Curvature.Exterior.LapseEquation.Coordinate
import Curvature.Geometry.Current.Invariant
import Curvature.Parabolic.GraphCoefficients.Bilinear

/-!
# Comparing the second-form lengths

For `st:fd094-1:graph-fields`, transporting the graph frame gives an
orthonormal frame for the physical metric. The Euclidean matrix bound
is used only after identifying the geometric length exactly.
-/

open Module
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Real

namespace Curvature.Exterior.GraphFields

open Einstein (Mat SpatialVector)
open Initial.Continuity (frame frame_pairing norm₂)
open RicciCoordinates (form)
open Weighted.TensorChange (Comparable)

theorem length_pullback {G K H A : Mat 3} {L : SpatialVector →L[ℝ] SpatialVector} {a : ℝ}
    (hg : G.PosDef) (hh : H.PosDef) (hl : L.IsInvertible) (ha : 0 ≤ a)
    (hm : ∀ u v, form H u v = form G (L u) (L v))
    (hk : ∀ u v, form A u v = form (a • K) (L u) (L v)) :
    norm₂ H (fun u v => form A u v) = a * norm₂ G (fun u v => form K u v) := by
  obtain ⟨b,hb,eb⟩ := LapseEquation.frame_basis hh
  obtain ⟨c,hc,ec⟩ := LapseEquation.frame_basis hg
  obtain ⟨e,he⟩ := hl
  let b' := b.map e.toLinearEquiv
  have eb' (i : Fin 3) : b' i = L (frame H i) := by
    rw [show b' = _ from rfl,Basis.map_apply,eb,← he]
    rfl
  have hb' : Observer.OrthoFrame (form G).toBilinForm b' := by
    intro i j
    rw [ContinuousLinearMap.toBilinForm_apply,eb',eb',← hm,← eb,← eb]
    exact hb i j
  have hv := Current.norm_double_sum_invariant hb' hc (form K).toBilinForm
  simp only [ContinuousLinearMap.toBilinForm_apply,Real.norm_eq_abs,sq_abs,eb',ec] at hv
  have hs (u v) : form (a • K) u v = a * form K u v := by
    rw [RicciCoordinates.form_apply,RicciCoordinates.form_apply]
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  unfold norm₂
  simp only [hk,hs,mul_pow,← Finset.mul_sum]
  rw [hv,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha]

theorem length_le {H : Mat 3} (hh : H.PosDef) (hc : Comparable H (1/2) 2) (A : Mat 3) :
    norm₂ H (fun u v => form A u v) ≤ 12 * ‖A‖ := by
  have hf (i : Fin 3) : ‖frame H i‖ ≤ 2 := by
    have h := (hc (frame H i)).1
    rw [← Parabolic.Graph.form_dot,frame,frame_pairing hh,real_inner_self_eq_norm_sq,
      Sobolev.norm_axis,one_pow] at h
    unfold frame
    nlinarith
  have he (i j : Fin 3) : |form A (frame H i) (frame H j)| ≤ ‖A‖ * (2*2) :=
    (Parabolic.Graph.form_bound _ _ _).trans (mul_le_mul (opNorm_le_frobenius _)
      (mul_le_mul (hf i) (hf j) (norm_nonneg _) (by norm_num)) (by positivity) (norm_nonneg _))
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (‖A‖ * (2*2))^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (he i j) 2
    _ = _ := by simp; ring

end Curvature.Exterior.GraphFields
