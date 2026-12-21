import Curvature.Bel.GraphInput.Projection
import Curvature.Bel.OtherTraces.Flat
import Curvature.Bel.BoundaryAlgebra
import Curvature.Bel.OpenData.Actions
import Curvature.Bel.Realization.Density

/-!
# Comparing time-axis insertion and the normal insertion

Lemma 19.43. On a spacelike graph, the Gram weight of the time
axis and the graph tangent columns is the spacetime density times
the spatial Jacobian. Pairing with the graph normal gives its sign.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Matrix Manifold
noncomputable section

namespace Curvature.Bel.GraphInput

open Sobolev (axis)
open BoundaryAlgebra

private theorem dim : finrank ℝ ChartPoint = 4 := by
  simp [ChartPoint,ChartSpace,Sobolev.Domain,finrank_prod]

theorem det_axis (B : ChartSpace →L[ℝ] ChartPoint) :
    (Region.basis.toMatrix (Fin.cons (1,0) (fun i => B (axis i)))).det = (proj.comp B).det := by
  let A := Region.basis.toMatrix (Fin.cons (1,0) (fun i => B (axis i)))
  have ht : Aᵀ 0 0 = 1 := by
    simp [A,Basis.toMatrix_apply,repr_zero]
  have hx (i : Spatial) : Aᵀ 0 i.succ = 0 := by
    simp [A,Basis.toMatrix_apply,repr_succ]
  have hs : Aᵀ.submatrix Fin.succ Fin.succ =
      (Cuts.FaceDensity.matrix fun i => (proj.comp B) (axis i))ᵀ := by
    ext i j
    simp only [A,Matrix.submatrix_apply,Matrix.transpose_apply,Basis.toMatrix_apply,
      repr_succ,Fin.cons_succ]
    rfl
  change A.det = _
  rw [← Matrix.det_transpose,Cuts.FaceDensity.det_first _ hx,ht,hs,Matrix.det_transpose,
    one_mul,Cuts.FaceDensity.det_matrix]

theorem weight_axis (R : Region) {p : ChartPoint} (hp : p ∈ R.O)
    (B : ChartSpace →L[ℝ] ChartPoint) :
    weight (R.flat hp) (1,0) (fun i => B (axis i)) = R.density p * |(proj.comp B).det| := by
  rw [weight_eq _ Region.basis.orientation dim,volume_eq _ rfl,volumeIn,
    AlternatingMap.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    Basis.det_apply,det_axis]
  rfl

variable {R : Region} {p : ChartPoint} {N : ChartPoint}

theorem negative_time (hp : p ∈ R.O) (hu : R.g p N N = -1) (hf : R.g p N (R.T p) < 0) :
    R.g p N (1,0) < 0 := by
  have hn := (R.lapse p hp).1
  rw [R.symm hp,R.normal p hp] at hf
  have ht : 0 < N.1 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hn.le) h)) hf
  let X : ChartPoint := (1,0)
  have he : 0 ≤ R.g p (N - N.1 • X) (N - N.1 • X) := by
    by_cases hz : N - N.1 • X = 0
    · simp [hz]
    · exact (R.spatial_positive hp (by simp [X]) hz).le
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hu,R.symm hp X N] at he
  have hx : R.g p X X < 0 := R.time_timelike p hp
  change R.g p N X < 0
  by_contra! h
  nlinarith only [he,mul_nonneg ht.le h,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N.1) hx.le]

theorem tangent_span (hp : p ∈ R.O) (hu : R.g p N N = -1)
    {B : ChartSpace →L[ℝ] ChartPoint} (hi : Function.Injective B)
    (ho : ∀ v, R.g p N (B v) = 0) :
    Submodule.span ℝ (range fun i => B (axis i)) = LinearMap.ker (R.flat hp N) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have he : (fun i => B (axis i)) = B.toLinearMap ∘ b := by
    funext i; simp [b,axis]
  rw [he,Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top]
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩; exact ho v
  · have hs : Function.Surjective (R.flat hp N) := by
      intro r
      exact ⟨-r • N,by rw [map_smul,R.flat_apply,hu,smul_eq_mul,neg_mul_neg,mul_one]⟩
    have hh := (R.flat hp N).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,dim] at hh
    rw [LinearMap.finrank_range_of_inj (f := B.toLinearMap) hi]
    simp [ChartSpace,Sobolev.Domain]
    omega

end Curvature.Bel.GraphInput
