import Curvature.Geometry.OrientedVolume.Atlas
import Curvature.Geometry.Gram
import Curvature.Geometry.RicciFrames

/-!
# The oriented metric volume on a normal product

For `st:fm010-3:volume-form`, compute the existing Lorentz volume in
the positive product charts. Its expression in terms of the spatial
Gram matrix applies to every tuple, including dependent columns.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Real
noncomputable section

namespace Curvature.NormalFoliation.OrientedVolume

open Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {I : Opens ℝ}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

variable (d : Data (E := E) I M) (b : Basis (Fin 3) ℝ E) (a : PositiveAtlas E M)

/-- The normalized metric volume for the time-first orientation. -/
def volume (q : I × M) : AlternatingMap ℝ (TangentSpace A q) ℝ (Fin 4) :=
  Bel.volume (d.smooth.flat q) (orientation b a q)

/-- Time first, with the spatial frame in the tangent of the leaf. -/
def productBasis (q : I × M) (f : Basis (Fin 3) ℝ (TangentSpace S q.2)) :
    Basis (Fin 4) ℝ (TangentSpace A q) := timeFirst f

theorem product_gram (q : I × M) (f : Basis (Fin 3) ℝ (TangentSpace S q.2)) :
    (LinearMap.BilinForm.toMatrix (productBasis q f) (d.smooth.flat q).toLinearMap).det =
      -(d.lapseValue q)^2 * ((d.h q.1 q.2).toBilinForm.toMatrix f).det := by
  let B := productBasis q f
  let G := LinearMap.BilinForm.toMatrix B (d.smooth.flat q).toLinearMap
  have he (i j) : G i j = d.metric q (B i) (B j) :=
    LinearMap.BilinForm.toMatrix_apply _ _ _ _
  have ht : B 0 = Data.timeField E q := timeFirst_zero f
  have hs (i : Fin 3) : B i.succ = (0,f i) := timeFirst_succ f i
  have h₀ : G 0 0 = -(d.lapseValue q)^2 := by rw [he,ht,d.time_time]
  have hz (i : Fin 3) : G 0 i.succ = 0 := by
    rw [he,ht,hs,d.metric_apply]
    simp [Data.timeField,time]
    change d.h q.1 q.2 0 (f i) = 0
    rw [map_zero,zero_apply]
  have hm : G.submatrix Fin.succ Fin.succ = (d.h q.1 q.2).toBilinForm.toMatrix f := by
    ext i j
    rw [Matrix.submatrix_apply,he,hs,hs,d.metric_apply,LinearMap.BilinForm.toMatrix_apply]
    simp
  rw [Bel.Cuts.FaceDensity.det_first G hz,hm,h₀]

theorem on_basis (q : I × M) {f : Basis (Fin 3) ℝ (TangentSpace S q.2)}
    (hf : Positive b a f) (v : Fin 4 → TangentSpace A q) :
    volume d b a q v =
      d.lapseValue q * √((d.h q.1 q.2).toBilinForm.toMatrix f).det * (productBasis q f).det v := by
  have ho : (productBasis q f).orientation = orientation b a q :=
    timeFirst_orientation _ _ ((positive_iff b a f).mp hf)
  have hh := d.riemannian q.1 q.1.property
  have hp := gram_det_positive f (d.h q.1 q.2).toBilinForm (hh.symm q.2) (hh.positive q.2)
  rw [volume,Bel.volume_eq _ ho,Bel.volumeIn,AlternatingMap.smul_apply,smul_eq_mul,
    product_gram,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos hp,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (d.lapse_pos q).le]

variable {χ : OpenPartialHomeomorph M E}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chart_gram (hχ : χ ∈ maximalAtlas S ∞ M) {q : I × M} (hx : q.2 ∈ χ.source) :
    (d.h q.1 q.2).toBilinForm.toMatrix (coordinateBasis hχ hx b) =
      Chart.gram (d.spatialIn χ (q.1,χ q.2)) b := by
  ext i j
  rw [Chart.gram_apply,Data.spatialIn,coefficients_apply hχ hx,
    LinearMap.BilinForm.toMatrix_apply]
  rfl

/-- In a positive product chart the columns are the components of the
four arguments in the ordered coordinate basis. -/
theorem formula (t : I) (hχ : χ ∈ a.charts) {q : I × M}
    (hq : q ∈ (box t χ).source) (v : Fin 4 → TangentSpace A q) :
    volume d b a q v =
      d.lapseValue q * √(Chart.gram (d.spatialIn χ (q.1,χ q.2)) b).det *
        ((coordinateBasis (box_atlas t (a.smooth _ hχ)) hq (timeFirst b)).toMatrix v).det := by
  have hf : Positive b a (coordinateBasis (a.smooth _ hχ) hq.2 b) :=
    (positive_iff b a _).mpr (spatial_orientation b a hχ hq.2)
  rw [on_basis d b a q hf,chart_gram d b (a.smooth _ hχ),Basis.det_apply,
    box_basis b t (a.smooth _ hχ)]
  rfl

end Curvature.NormalFoliation.OrientedVolume
