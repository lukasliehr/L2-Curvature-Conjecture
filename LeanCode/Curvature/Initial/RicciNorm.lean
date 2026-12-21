import Curvature.Initial.RicciNorm.Array
import Curvature.DivCurl.Notation.Components
import Curvature.Geometry.ThreeCurvature
import Curvature.Geometry.BorelNorm.Jets

/-!
# The Riemann and Ricci norms in dimension three

Lemma 53.4 (`st:fm067-1:ricci-norm`). Identify both Hilbert
norms using the same ordered orthonormal basis at the point.
The result permits arbitrary charts of the Riemannian metric.
-/

open Module
open scoped Manifold ContDiff
noncomputable section

namespace Curvature.Initial.RicciNorm
open DivCurl (tensorNorm_eq_arrayNorm sum_tuples_succ arrayNorm spatialNorm blockNorm)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [FiniteDimensional ℝ E] {g : BilinearField I M}
    (hg : IsRiemannian I g) {p : M}
    {b : Basis Spatial ℝ (TangentSpace I p)} (hb : Observer.OrthoFrame (g p).toBilinForm b)

def array (p : M) (b : Basis Spatial ℝ (TangentSpace I p)) : FourArray Spatial :=
  fun i j k l => hg.four p (b i) (b j) (b k) (b l)

theorem skew : PairSkew (array hg p b) :=
  ⟨fun _ _ _ _ => hg.four_swap_first _ _ _ _,fun _ _ _ _ => hg.four_swap_last _ _ _ _⟩

theorem four_norm {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {e : Basis Spatial ℝ V}
    (ho : ∀ i j, L (e i) (e j) = if i = j then 1 else 0)
    (F : Tensor V 0 4) :
    Tensor.metricNorm L F = spatialNorm (fun i j k l =>
      Tensor.components e 0 4 F (Fin.elim0,![i,j,k,l])) := by
  rw [tensorNorm_eq_arrayNorm ho,arrayNorm,Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
  simp only [sum_tuples_succ,Fintype.sum_subsingleton _ Fin.elim0]
  unfold spatialNorm
  congr 1

include hb in
theorem riemann :
    hg.tensorNorm (hg.jetTensor 0 p) = spatialNorm (array hg p b) := by
  letI := tangent_finite I p
  have ho : ∀ i j, hg.flat p (b i) (b j) = if i = j then 1 else 0 := hb
  rw [IsRiemannian.tensorNorm,four_norm ho]
  apply congrArg spatialNorm
  funext i j k l
  have he : b ∘ ![i,j,k,l] = ![b i,b j,b k,b l] := by
    funext a
    fin_cases a <;> rfl
  rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply,he,SmoothMetric.jetTensor,
    LinearEquiv.apply_symm_apply]
  rfl

include hb in
theorem ricci :
    hg.tensorNorm (hg.ricciJetTensor 0 p) = blockNorm (spatialRicci (array hg p b)) := by
  letI := tangent_finite I p
  have ho : ∀ i j, hg.flat p (b i) (b j) = if i = j then 1 else 0 := hb
  have hr := (hg.signed_traces (ε := fun _ => 1) (b := b) (by simp) hb).1
  simp only [one_mul] at hr
  rw [IsRiemannian.tensorNorm,DivCurl.tensorNorm_block ho]
  congr 1
  ext i j
  rw [DivCurl.tensorBlock,Matrix.of_apply,Tensor.components_eq_evaluate,
    ← Tensor.covariant_apply,SmoothMetric.ricciJetTensor,LinearEquiv.apply_symm_apply]
  exact hr (b i) (b j)

theorem comparison (hd : finrank ℝ E = 3) (p : M) :
    hg.tensorNorm (hg.ricciJetTensor 0 p) ≤ hg.tensorNorm (hg.jetTensor 0 p) ∧
    hg.tensorNorm (hg.jetTensor 0 p) ≤ 2 * hg.tensorNorm (hg.ricciJetTensor 0 p) := by
  obtain ⟨b,hb⟩ := hg.frame_three p hd
  rw [riemann hg hb,ricci hg hb]
  exact compare (skew hg)

end Curvature.Initial.RicciNorm
