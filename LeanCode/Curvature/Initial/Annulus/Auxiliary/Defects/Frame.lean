import Curvature.Initial.Annulus.Auxiliary.Defects.Extraction
import Curvature.Initial.Annulus.Auxiliary.Geometric.Frame

/-!
# Conversion of defect entries to geometric lengths

Use the positive square-root frame in the definition of the
auxiliary defects. The covariant derivative is bundled as a real
bilinear form so the two frame arguments can be estimated together.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary.Defects
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (field)
open Continuity (frame)
open Sobolev (axis)

variable {L B : ℝ} {D : Sample L} {x : Ambient}

theorem triple {u : Fin 3 → ℝ} (hB : 0 ≤ B) (h : ∀ i, |u i| ≤ B) :
    √(∑ i, u i ^ 2) ≤ 3 * B := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine le_trans (b := ∑ _ : Fin 3, B^2) (Finset.sum_le_sum fun i _ => ?_) ?_
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  · simp
    nlinarith [sq_nonneg B]

theorem dE_bound (hB : 0 ≤ B)
    (h : ∀ i, ‖fderiv ℝ (E D.g D.k) x (axis i)‖ ≤ B) :
    dELength D.g D.k x ≤ 3 * (6 * B) := by
  refine triple (by positivity) fun i => ?_
  let T := fderiv ℝ (E D.g D.k) x
  let v := frame (D.g x) i
  have he : T v = ∑ j, v j * T (axis j) := by
    simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg T (Sobolev.sum_coord_axis v)).symm
  change |T v| ≤ _
  rw [he]
  refine (Geometric.sum3 (M := 2*B) fun j => ?_).trans_eq (by ring)
  rw [abs_mul]
  exact mul_le_mul ((PiLp.norm_apply_le v j).trans (Geometric.frame_le D.h x i))
    (h j) (abs_nonneg _) (by norm_num)

theorem J_bound (hB : 0 ≤ B) (h : ‖J D.g D.k x‖ ≤ B) :
    jLength D.g D.k x ≤ 3 * (B * 2) := by
  refine triple (by positivity) fun i => ?_
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul h (Geometric.frame_le D.h x i) (norm_nonneg _) hB)

def covForm (g k : Field) (x : Ambient) : Chart.Form Ambient :=
  (innerSL ℝ ∘L fderiv ℝ (J g k) x) -
    ((ContinuousLinearMap.compL ℝ Ambient Ambient ℝ (innerSL ℝ (J g k x))) ∘L
      Chart.christoffel (field g) x)

theorem cov_bound (hB : 0 ≤ B)
    (h : ∀ i j, |covJ D.g D.k x (axis i) (axis j)| ≤ B) :
    covJLength D.g D.k x ≤ 108 * B :=
  Geometric.two_bound D.h x (covForm D.g D.k x) hB h

end Curvature.Initial.Annulus.Auxiliary.Defects
