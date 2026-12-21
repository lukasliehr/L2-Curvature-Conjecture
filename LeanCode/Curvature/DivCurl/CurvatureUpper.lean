import Curvature.DivCurl.SpatialBounds

/-!
# The upper ambient curvature bound in arrays

For `lem:divcurl:curvature-by-data` separate the electric, Codazzi
and purely spatial terms, and only then use the maximal constraint.
-/

open scoped Real
noncomputable section

namespace Curvature.DivCurl

theorem blockNorm_sub (k h : Block) : blockNorm (k - h) ≤ blockNorm k + blockNorm h := by
  simp only [blockNorm_eq,arrayNorm_eq]
  exact norm_sub_le (WithLp.toLp 2 (fun p : Spatial × Spatial => k p.1 p.2) :
    EuclideanSpace ℝ (Spatial × Spatial)) (WithLp.toLp 2 (fun p => h p.1 p.2))

private theorem triple (D : ThreeArray Spatial) :
    threeNorm D = arrayNorm (fun p : Spatial × Spatial × Spatial => D p.1 p.2.1 p.2.2) := by
  simp only [threeNorm,arrayNorm,Fintype.sum_prod_type]

theorem codazzi_upper (D : ThreeArray Spatial) :
    threeNorm (fun i j l => D i j l - D j i l) ≤ 2 * threeNorm D := by
  let A := fun p : Spatial × Spatial × Spatial => D p.1 p.2.1 p.2.2
  let e : Equiv.Perm (Spatial × Spatial × Spatial) :=
    ⟨fun (i,j,l) => (j,i,l),fun (i,j,l) => (j,i,l),fun _ => rfl,fun _ => rfl⟩
  rw [triple,triple,two_mul]
  change arrayNorm (A - A ∘ e) ≤ arrayNorm A + arrayNorm A
  refine le_trans (b := arrayNorm A + arrayNorm (A ∘ e)) ?_ (by rw [arrayNorm_reindex])
  simp only [arrayNorm_eq]
  exact norm_sub_le (WithLp.toLp 2 A : EuclideanSpace ℝ _) (WithLp.toLp 2 (A ∘ e))

namespace ComponentEquations

variable {R : Components} {S : FourArray Spatial} {Ric k : Block}
    {D : ThreeArray Spatial} {scal : ℝ} (h : ComponentEquations R S Ric k D scal)

include h

theorem spatial_upper :
    spatialNorm (spatialBlock R) ≤ spatialNorm S + 2 * blockNorm k ^ 2 := by
  have he : spatialBlock R = S + cross₁ k k - cross₂ k k := by
    funext i j p l
    exact h.gauss i j p l
  rw [he]
  refine (spatial_sub _ _).trans ((add_le_add (spatial_add _ _) le_rfl).trans_eq ?_)
  rw [(cross_norm k k).1,(cross_norm k k).2]
  ring

theorem spacetime_upper (hs : S = spatialModel Ric) :
    spacetimeNorm R ≤ 12 * blockNorm Ric + 4 * blockNorm k ^ 2 + 4 * threeNorm D := by
  let E := blockNorm (Ric - k * k)
  let C := threeNorm (fun i j l => D i j l - D j i l)
  let B := spatialNorm (spatialBlock R)
  have he : 0 ≤ E := blockNorm_nonneg _
  have hc : 0 ≤ C := threeNorm_nonneg _
  have hb : 0 ≤ B := spatialNorm_nonneg _
  have ha : spacetimeNorm R ≤ 2 * E + 2 * C + B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [h.norm_sq]
    change 4 * E ^ 2 + 4 * C ^ 2 + B ^ 2 ≤ _
    nlinarith [mul_nonneg he hc,mul_nonneg he hb,mul_nonneg hc hb]
  have hE : E ≤ blockNorm Ric + blockNorm k ^ 2 :=
    (blockNorm_sub _ _).trans (add_le_add le_rfl (blockNorm_square k))
  have hC : C ≤ 2 * threeNorm D := codazzi_upper D
  have hB : B ≤ 10 * blockNorm Ric + 2 * blockNorm k ^ 2 :=
    h.spatial_upper.trans (add_le_add (hs ▸ spatial_model_bound Ric) le_rfl)
  linarith only [ha,hE,hC,hB]

theorem upper_by_data (ht : scal = Ric.trace) :
    12 * blockNorm Ric + 4 * blockNorm k ^ 2 + 4 * threeNorm D ≤
      19 * (blockNorm Ric + threeNorm D) := by
  have hh : blockNorm k ^ 2 ≤ √3 * blockNorm Ric := by
    rw [← h.scalar,ht]
    exact (le_abs_self _).trans (block_trace_bound Ric)
  have hl : 4 * √3 ≤ 7 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith only [hh,mul_le_mul_of_nonneg_right hl (blockNorm_nonneg Ric),threeNorm_nonneg D]

end ComponentEquations
end Curvature.DivCurl
