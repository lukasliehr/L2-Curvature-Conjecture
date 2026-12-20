import Curvature.Harmonic.Flatten.Comparison
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The divergence coefficient near the identity

For `st:fd019-3:coefficient` take a single compact symmetric matrix
ball before choosing any metric. The first and second derivatives are
ambient derivatives, even though the compact ball used for the estimates
only includes symmetric matrices.
-/

open Filter Metric Set
open scoped Matrix Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Real
noncomputable section

namespace Curvature.Harmonic.Finish
open RicciCoordinates (Mat coord)

variable {G : Mat 3} {δ : ℝ}

theorem close_bounds (hb : ‖G - 1‖ ≤ δ) (v : X) :
    (1-δ) * ‖v‖^2 ≤ v.ofLp ⬝ᵥ G *ᵥ v.ofLp ∧
    v.ofLp ⬝ᵥ G *ᵥ v.ofLp ≤ (1+δ) * ‖v‖^2 := by
  have he := abs_le.mp (Flatten.quadratic_error hb v)
  have hi : v.ofLp ⬝ᵥ (1 : Mat 3) *ᵥ v.ofLp = ‖v‖^2 := by
    rw [Matrix.one_mulVec,← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]
  rw [hi] at he
  constructor <;> linarith

theorem positive_of_close (hs : G.IsSymm) (hb : ‖G - 1‖ ≤ 1/4) : G.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hs)
  intro x hx
  let v : X := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h => hx (congrArg WithLp.ofLp h)
  rw [star_trivial]
  exact (mul_pos (by norm_num : (0:ℝ) < 1-1/4)
    (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (close_bounds hb v).1

def densityMatrix (G : Mat 3) : Mat 3 := √G.det • G⁻¹

theorem density_symmetric (hs : G.IsSymm) : (densityMatrix G).IsSymm := hs.inv.smul _

@[simp] theorem density_one : densityMatrix 1 = 1 := by simp [densityMatrix]

private theorem det_smooth : ContDiff ℝ ∞ (fun G : Mat 3 => G.det) := by
  have h (a b : Fin 3) : ContDiff ℝ ∞ (fun G : Mat 3 => G a b) := (coord a b).contDiff
  simp_rw [Matrix.det_fin_three]
  exact ((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub
    (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
    (((h 0 1).mul (h 1 0)).mul (h 2 2))).add
    (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
    (((h 0 2).mul (h 1 0)).mul (h 2 1)) |>.sub
    (((h 0 2).mul (h 1 1)).mul (h 2 0))

theorem density_smooth (hG : G.PosDef) : ContDiffAt ℝ ∞ densityMatrix G := by
  have hu := G.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  have hi : ContDiffAt ℝ ∞ (fun B : Mat 3 => B⁻¹) G := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact contDiffAt_ringInverse ℝ hu.unit
  exact (det_smooth.contDiffAt.sqrt hG.det_pos.ne').smul hi

-- Pin the operator norms to the same Frobenius structures as the
-- matrix derivatives, without changing any global instance.
local instance : NormedAddCommGroup (Mat 3 →L[ℝ] Mat 3) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Mat 3) (F := Mat 3)
local instance : NormedSpace ℝ (Mat 3 →L[ℝ] Mat 3) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := Mat 3) (F := Mat 3)
local instance : NormedAddCommGroup (Mat 3 →L[ℝ] Mat 3 →L[ℝ] Mat 3) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Mat 3)
    (F := Mat 3 →L[ℝ] Mat 3)

theorem density_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ G : Mat 3, G.IsSymm → ‖G - 1‖ ≤ 1/4 →
    ‖densityMatrix G - 1‖ ≤ C * ‖G - 1‖ ∧ ‖fderiv ℝ densityMatrix G‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ densityMatrix) G‖ ≤ C := by
  let K := {G : Mat 3 | G.IsSymm} ∩ Metric.closedBall (1 : Mat 3) (1/4)
  have hs : IsClosed {G : Mat 3 | G.IsSymm} := isClosed_eq continuous_id.matrix_transpose continuous_id
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_left hs
  have hv : Convex ℝ K := by
    refine Convex.inter ?_ (convex_closedBall _ _)
    intro A hA B hB a b _ _ _
    exact ((show A.IsSymm from hA).smul a).add ((show B.IsSymm from hB).smul b)
  have hd (G : Mat 3) (hG : G ∈ K) : ContDiffAt ℝ ∞ densityMatrix G :=
    density_smooth (positive_of_close hG.1 (by simpa only [mem_closedBall,dist_eq_norm] using hG.2))
  have hd₁ : ContinuousOn (fderiv ℝ densityMatrix) K :=
    fun G hG => ((hd G hG).continuousAt_fderiv (by simp)).continuousWithinAt
  have hd₂ : ContinuousOn (fderiv ℝ (fderiv ℝ densityMatrix)) K :=
    fun G hG => (((hd G hG).fderiv_right (m := ∞) (by simp)).continuousAt_fderiv
      (by simp)).continuousWithinAt
  obtain ⟨C₁,h₁⟩ := hk.exists_bound_of_continuousOn hd₁
  obtain ⟨C₂,h₂⟩ := hk.exists_bound_of_continuousOn hd₂
  let C := max 1 (max C₁ C₂)
  have hb (G) (hG : G ∈ K) : ‖fderiv ℝ densityMatrix G‖ ≤ C :=
    (h₁ G hG).trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨C,le_max_left _ _,fun G hG h => ?_⟩
  have hK : G ∈ K := ⟨hG,by rwa [mem_closedBall,dist_eq_norm]⟩
  have hone : (1:Mat 3) ∈ K := ⟨Matrix.isSymm_one,mem_closedBall_self (by norm_num)⟩
  have he := hv.norm_image_sub_le_of_norm_fderiv_le
    (fun B hB => (hd B hB).differentiableAt (by simp)) hb hone hK
  rw [density_one] at he
  exact ⟨he,hb _ hK,(h₂ _ hK).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end Curvature.Harmonic.Finish
