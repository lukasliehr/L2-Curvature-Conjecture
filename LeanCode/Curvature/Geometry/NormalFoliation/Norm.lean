import Curvature.Geometry.NormalFoliation.Hessian
import Curvature.Geometry.MetricDefinitions.Pairing
import Curvature.Tensor.Bilinear

/-!
# Norm and trace of the second form

The contractions in `st:geometry:normal-foliation` agree with the
positive tensor norm from `st:geometry:metric-def`. The shape operator
and both scalar contractions are jointly smooth in the product chart.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.NormalFoliation.Block
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {n : ℝ × E → ℝ} {h : ℝ × E → Form E}
    {g : ℝ × E → Form (ℝ × E)} {z : ℝ × E} (B : Block U n h g)
include B

theorem shape_smooth : ContDiffOn ℝ ∞ (shape h (k n g)) U :=
  B.inverse_smooth.clm_comp B.k_smooth

theorem mean_smooth : ContDiffOn ℝ ∞ (mean h (k n g)) U :=
  (traceL (E := E)).contDiff.comp_contDiffOn B.shape_smooth

theorem normSq_smooth : ContDiffOn ℝ ∞ (normSq h (k n g)) U :=
  (traceL (E := E)).contDiff.comp_contDiffOn (B.shape_smooth.clm_comp B.shape_smooth)

def spatialFlat (hz : z ∈ U) : E ≃ₗ[ℝ] Dual ℝ E :=
  (h z).toBilinForm.toDual (by
    constructor <;> intro v hv <;> exact by_contra fun hn => (B.spacelike z hz v hn).ne' (hv v))

theorem spatialFlat_apply (hz : z ∈ U) (v w : E) : B.spatialFlat hz v w = h z v w := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem inverse_ortho (hz : z ∈ U) (b : Basis ι ℝ E)
    (hb : Observer.OrthoFrame (h z).toBilinForm b) (i : ι) :
    (h z).inverse (dual b i) = b i := by
  apply (B.spatial_invertible hz).injective
  rw [(B.spatial_invertible hz).self_apply_inverse]
  apply ContinuousLinearMap.ext
  intro u
  rw [dual_apply, ← hb.coord,ContinuousLinearMap.toBilinForm_apply,B.spatial_symm hz]

theorem mean_ortho (hz : z ∈ U) (b : Basis ι ℝ E)
    (hb : Observer.OrthoFrame (h z).toBilinForm b) (K : ℝ × E → Form E) :
    mean h K z = ∑ i, K z (b i) (b i) := by
  rw [mean,traceL_eq_sum _ b]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← hb.coord,ContinuousLinearMap.toBilinForm_apply,B.shape_lower hz]

theorem normSq_ortho (hz : z ∈ U) (b : Basis ι ℝ E)
    (hb : Observer.OrthoFrame (h z).toBilinForm b) :
    normSq h (k n g) z = ∑ i, ∑ j, k n g z (b i) (b j) ^ 2 := by
  rw [B.normSq_coordinates hz b]
  simp only [raised,B.inverse_ortho hz b hb,sq]

theorem normSq_nonneg (hz : z ∈ U) : 0 ≤ normSq h (k n g) z := by
  obtain ⟨b,hb⟩ := exists_ortho_frame (B := (h z).toBilinForm) (B.spatial_symm hz)
    (B.spacelike _ hz) rfl
  rw [B.normSq_ortho hz b hb]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem normSq_metricPair (hz : z ∈ U) :
    normSq h (k n g) z = Tensor.metricPair (B.spatialFlat hz) 0 2
      (Tensor.ofBilinear (k n g z).toBilinForm) (Tensor.ofBilinear (k n g z).toBilinForm) := by
  obtain ⟨b,hb⟩ := exists_ortho_frame (B := (h z).toBilinForm) (B.spatial_symm hz)
    (B.spacelike _ hz) rfl
  have he (i j) : B.spatialFlat hz (b i) (b j) = if i = j then 1 else 0 := hb i j
  rw [B.normSq_ortho hz b hb,Tensor.metricPair_ortho he,Fintype.sum_prod_type,
    Fintype.sum_subsingleton _ Fin.elim0,← (finTwoArrowEquiv (Fin (finrank ℝ E))).symm.sum_comp,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [Tensor.components_eq_evaluate,Tensor.ofBilinear_apply,sq]
    rfl

theorem normSq_metricNorm (hz : z ∈ U) :
    normSq h (k n g) z =
      Tensor.metricNorm (B.spatialFlat hz) (Tensor.ofBilinear (k n g z).toBilinForm) ^ 2 := by
  rw [Tensor.metricNorm,← B.normSq_metricPair hz,Real.sq_sqrt (B.normSq_nonneg hz)]

end Curvature.NormalFoliation.Block
