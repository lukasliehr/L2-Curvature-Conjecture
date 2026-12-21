import Curvature.SpatialCap.Setting.Region

/-!
# Densities in the two spatial metrics

For Definition 128.1 (`st:spatial-cap:setting`), (C7), the metric
matrix in either spatial parametrization is symmetric. Its eigenvalue
bounds control the determinant and the cotangent norm at once.
-/

open Matrix Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSpace ChartSmooth)
open Harmonic (X)
open ScalarRegion (column areaWeight timeAxis)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)

def matrix (G : Chart.Form X) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => G (axis i) (axis j)

theorem quadratic (G : Chart.Form X) (v : X) :
    v.ofLp ⬝ᵥ matrix G *ᵥ v.ofLp = G v v := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have he : b.equivFun.symm v.ofLp = v := by
    apply b.equivFun.symm_apply_eq.mpr
    ext i
    simp [b]
  have h : Chart.gram G b = matrix G := by
    ext i j
    rw [Chart.gram_apply,matrix,Matrix.of_apply]
    simp [axis,b]
  rw [← h,Chart.gram,LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
  change G (b.equivFun.symm v.ofLp) (b.equivFun.symm v.ofLp) = _
  rw [he]

theorem density_bound {Λ : ℝ} (hΛ : 1 ≤ Λ) {G : Chart.Form X} (hs : ∀ v w, G v w = G w v)
    (hc : Comparable Λ G) :
    √(matrix G).det ∈ Icc (Λ^(-(3:ℝ)/2)) (Λ^(3/2:ℝ)) ∧
    ∀ v : X, Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ (matrix G)⁻¹ *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ (matrix G)⁻¹ *ᵥ v.ofLp ≤ Λ * ‖v‖^2 := by
  have hp := zero_lt_one.trans_le hΛ
  have hsym : (matrix G).IsSymm := by ext i j; exact hs _ _
  obtain ⟨_,⟨hl,hu⟩,hv⟩ := positive_matrix_bounds hsym (inv_pos.mpr hp)
    ((inv_le_one_of_one_le₀ hΛ).trans hΛ) (fun v => by rw [quadratic]; exact hc v)
  have he : √(Λ^3) = Λ^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul hp.le]
    norm_num
  have he' : √((Λ⁻¹)^3) = Λ^(-(3:ℝ)/2) := by
    rw [inv_pow,Real.sqrt_inv,he,neg_div,Real.rpow_neg hp.le]
  rw [inv_inv] at hv
  exact ⟨⟨he'.symm.trans_le (Real.sqrt_le_sqrt hl),(Real.sqrt_le_sqrt hu).trans_eq he⟩,hv⟩

variable {p : Parameters} {C : Cylinder p}

theorem Cylinder.density_bounds (C : Cylinder p) {z : ChartPoint} (hz : z ∈ slab) :
    C.ρ z ∈ Icc (p.Λ^(-(3:ℝ)/2)) (p.Λ^(3/2:ℝ)) :=
  (density_bound p.one_le (G := C.slice z)
    (fun _ _ => C.symm hz _ _) (C.comparison _ hz)).1

theorem Region.density_bounds (R : Region C) {x : X} (hx : x ∈ ball (0:X) p.RV) :
    R.density x ∈ Icc (p.Λ^(-(3:ℝ)/2)) (p.Λ^(3/2:ℝ)) := by
  have hz := p.subset (R.graph_sub (ball_subset_ball p.margin.le hx))
  exact (density_bound p.one_le (G := R.metric x)
    (fun _ _ => C.symm hz _ _) (R.comparison _ hx)).1

end Curvature.SpatialCap
