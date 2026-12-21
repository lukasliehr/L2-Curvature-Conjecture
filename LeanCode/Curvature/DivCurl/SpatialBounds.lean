import Curvature.DivCurl.Weyl
import Curvature.DivCurl.Components.Slice

/-!
# Euclidean array bounds for the three-dimensional identity

For `lem:divcurl:curvature-by-data` the two products of Kronecker
symbols have squared distance twelve, rather than the bound from
separate triangles. This gives the numerical constant ten.
-/

open scoped Real
noncomputable section

namespace Curvature.DivCurl

private abbrev Quad := (Spatial × Spatial) × (Spatial × Spatial)
private def tuple (R : FourArray Spatial) (a : Quad) := R a.1.1 a.1.2 a.2.1 a.2.2

private theorem spatial_as_array (R : FourArray Spatial) : spatialNorm R = arrayNorm (tuple R) := by
  simp only [spatialNorm,arrayNorm,tuple,Fintype.sum_prod_type]

theorem spatial_add (R S : FourArray Spatial) :
    spatialNorm (R + S) ≤ spatialNorm R + spatialNorm S := by
  simp only [spatial_as_array]
  exact arrayNorm_add _ _

theorem spatial_sub (R S : FourArray Spatial) :
    spatialNorm (R - S) ≤ spatialNorm R + spatialNorm S := by
  simp only [spatial_as_array,arrayNorm_eq]
  exact norm_sub_le (WithLp.toLp 2 (tuple R) : EuclideanSpace ℝ Quad) (WithLp.toLp 2 (tuple S))

theorem spatial_mul (c : ℝ) (R : FourArray Spatial) :
    spatialNorm (c • R) = |c| * spatialNorm R := by
  simp only [spatial_as_array,arrayNorm_eq]
  exact norm_smul c (WithLp.toLp 2 (tuple R) : EuclideanSpace ℝ Quad)

private def perm₁ : Quad ≃ Quad :=
  ⟨fun ((i,j),k,l) => ((i,k),j,l),fun ((i,j),k,l) => ((i,k),j,l),fun _ => rfl,fun _ => rfl⟩

private def perm₂ : Quad ≃ Quad :=
  ⟨fun ((i,j),k,l) => ((i,l),j,k),fun ((i,j),k,l) => ((i,k),l,j),fun _ => rfl,fun _ => rfl⟩

def cross₁ (A B : Block) : FourArray Spatial := fun i j k l => A i k * B j l
def cross₂ (A B : Block) : FourArray Spatial := fun i j k l => A i l * B j k

theorem cross_norm (A B : Block) :
    spatialNorm (cross₁ A B) = blockNorm A * blockNorm B ∧
    spatialNorm (cross₂ A B) = blockNorm A * blockNorm B := by
  let a := fun p : Spatial × Spatial => A p.1 p.2
  let b := fun p : Spatial × Spatial => B p.1 p.2
  let P := fun t : Quad => a t.1 * b t.2
  simp only [spatial_as_array,blockNorm_eq]
  exact ⟨(arrayNorm_reindex perm₁ P).trans (arrayNorm_product a b),
    (arrayNorm_reindex perm₂ P).trans (arrayNorm_product a b)⟩

theorem block_trace_bound (r : Block) : |r.trace| ≤ √3 * blockNorm r := by
  have hh := arrayNorm_trace (fun t : Unit × Spatial × Spatial => r t.2.1 t.2.2) (by simp)
  change arrayNorm (fun _ : Unit => ∑ i, r i i) ≤ _ at hh
  rw [arrayNorm_scalar] at hh
  simpa only [arrayNorm,Fintype.sum_prod_type,Fintype.sum_unique,blockNorm,trace_apply] using hh

def kronecker : Block := Matrix.of delta

theorem kronecker_norm : blockNorm kronecker = √3 := by
  norm_num [blockNorm,kronecker,delta,Fin.sum_univ_three]

theorem cross_difference :
    spatialNorm (cross₁ kronecker kronecker - cross₂ kronecker kronecker) = √12 := by
  simp +decide [spatialNorm,cross₁,cross₂,kronecker,delta,Fin.sum_univ_three]
  norm_num

theorem spatial_model_bound (r : Block) :
    spatialNorm (spatialModel r) ≤ 10 * blockNorm r := by
  let A := cross₁ kronecker r
  let B := cross₁ r kronecker
  let C := cross₂ kronecker r
  let D := cross₂ r kronecker
  let Z := cross₁ kronecker kronecker - cross₂ kronecker kronecker
  have he : spatialModel r = A + B - C - D - (r.trace / 2) • Z := by
    funext i j k l
    change _ = delta i k * r j l + r i k * delta j l - delta i l * r j k -
      r i l * delta j k - (r.trace/2) * (delta i k * delta j l - delta i l * delta j k)
    unfold spatialModel
    ring
  have ha := cross_norm kronecker r
  have hb := cross_norm r kronecker
  rw [kronecker_norm] at ha hb
  have hz : spatialNorm ((r.trace / 2) • Z) ≤ 3 * blockNorm r := by
    rw [spatial_mul,show spatialNorm Z = √12 from cross_difference,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ √3 * blockNorm r / 2 * √12 := by gcongr; exact block_trace_bound r
      _ = 3 * blockNorm r := by
        have h : √3 * √12 = 6 := by
          rw [← Real.sqrt_mul (by norm_num),show (3:ℝ)*12 = 6^2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        linear_combination blockNorm r / 2 * h
  have hx : 4 * √3 ≤ 7 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [he]
  refine (spatial_sub _ _).trans ((add_le_add (spatial_sub _ _) hz).trans ?_)
  refine (add_le_add (add_le_add (spatial_sub _ _) le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (spatial_add A B) le_rfl) le_rfl) le_rfl).trans ?_
  rw [show spatialNorm A = _ from ha.1,show spatialNorm B = _ from hb.1,
    show spatialNorm C = _ from ha.2,show spatialNorm D = _ from hb.2]
  linarith [mul_le_mul_of_nonneg_right hx (blockNorm_nonneg r)]

end Curvature.DivCurl
