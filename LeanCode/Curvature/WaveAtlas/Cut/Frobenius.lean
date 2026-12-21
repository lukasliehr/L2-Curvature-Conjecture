import Curvature.WaveAtlas.Cut.Initial
import Curvature.Einstein.Filled.Initial.Data

/-!
# Frobenius matrices and the full Euclidean entry arrays

The entry map is a real linear isometry. It commutes with weak
derivatives of all orders, so both versions of the fill estimates
give the same bounds, including for the first derivative tuple.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.WaveAtlas.Cut

open Harmonic (X)
open Sobolev (Gradient classicalGradient)
open Weighted (unweightedNorm weightedNorm)
open Einstein (Mat)
open Extension.Ball.Density (D₁)

def pack : Mat 3 →L[ℝ] EndChart.Array :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => WithLp.toLp 2 fun ij => A ij.1 ij.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem pack_norm (A : Mat 3) : ‖pack A‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,frobenius_norm_sq]
  rfl

def packFirst : Gradient 3 (Mat 3) →L[ℝ] Gradient 3 EndChart.Array where
  toFun A := WithLp.toLp 2 fun i => pack (A i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => pack.continuous.comp (PiLp.continuous_apply 2 _ i))

theorem packFirst_norm (A : Gradient 3 (Mat 3)) : ‖packFirst A‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (pack_norm (A i))

theorem gradient_pack {f : X → Mat 3} (hf : ContDiff ℝ ∞ f) :
    classicalGradient (pack ∘ f) = packFirst ∘ D₁ f := by
  funext x
  rw [classicalGradient,(pack.hasFDerivAt.comp x
    ((hf.differentiable (by simp)) x).hasFDerivAt).fderiv]
  rfl

section Isometry
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (T : E →L[ℝ] V) (ht : ∀ x, ‖T x‖ = ‖x‖)
    {f : X → E} {Ω : Weighted.Region} {m : ℕ} (hf : Weighted.LocalSobolev Ω m f)

include ht hf

theorem pack_unweighted : unweightedNorm Ω m (T ∘ f) = unweightedNorm Ω m f := by
  refine congrArg (· ^ (1/2:ℝ)) (Finset.sum_congr rfl fun α _ => congrArg (· ^ 2) ?_)
  rw [eLpNorm_congr_ae (Weighted.derivative_unique ((hf.weak α).postcomp T))]
  exact eLpNorm_congr_norm_ae (.of_forall fun _ => ht _)

theorem pack_weighted (δ : ℝ) : weightedNorm Ω m δ (T ∘ f) = weightedNorm Ω m δ f := by
  refine congrArg (· ^ (1/2:ℝ)) (Finset.sum_congr rfl fun α _ => congrArg (· ^ 2) ?_)
  apply eLpNorm_congr_norm_ae
  filter_upwards [Weighted.derivative_unique ((hf.weak α).postcomp T)] with x hx
  rw [Weighted.weightedPartial,Weighted.weightedPartial,hx,Function.comp_apply,← map_smul,ht]

end Isometry

theorem matrix_weighted {f : X → Mat 3} {v : X → EndChart.Array}
    (hf : ContDiff ℝ ∞ f) (he : pack ∘ f = v) (m : ℕ) (δ : ℝ) :
    weightedNorm ⊤ m δ f = weightedNorm ⊤ m δ v := by
  subst v
  exact (pack_weighted pack pack_norm (CutoffEstimates.local_all hf.contDiffOn m) δ).symm

theorem matrix_ordinary {f : X → Mat 3} {v : X → EndChart.Array}
    (hf : ContDiff ℝ ∞ f) (he : pack ∘ f = v) (m : ℕ) :
    unweightedNorm ⊤ m f = unweightedNorm ⊤ m v := by
  subst v
  exact (pack_unweighted pack pack_norm (CutoffEstimates.local_all hf.contDiffOn m)).symm

theorem gradient_norm {f : X → Mat 3} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    unweightedNorm ⊤ j (classicalGradient (pack ∘ f)) = unweightedNorm ⊤ j (D₁ f) := by
  rw [gradient_pack hf]
  have hs : ContDiff ℝ ∞ (D₁ f) := (contDiff_piLp 2).mpr fun _ =>
    (hf.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply contDiff_const
  exact pack_unweighted packFirst packFirst_norm (CutoffEstimates.local_all hs.contDiffOn j)

end Curvature.WaveAtlas.Cut
