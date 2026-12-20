import Curvature.DivCurl.Assembly.Continuity
import Curvature.DivCurl.Components.Transfer

/-!
# Ricci norm and its comparison with curvature

Corollary 135.9, `lem:divcurl:spacetime`. The pointwise comparison follows
from the electric part of the vacuum component equations. Continuity of
Ricci uses the smooth representative of the spatial metric on a single
neighbourhood of each point.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

open Atlas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o) {p : M}

local notation "I" => 𝓘(ℝ, E)

theorem continuous_ricciLength : Continuous h.ricciLength := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let χ := chartAt E p
  let b := finBasis ℝ E
  let G := h.spatial.representative p
  obtain ⟨O, hO⟩ := h.spatial.representative_spec p
  let W := χ.target ∩ O
  have hp : p ∈ χ.source := mem_chart_source E p
  have hpW : χ p ∈ W := ⟨χ.map_source hp, hO.mem⟩
  have hχ : χ ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hatlas : HasChartExtensions I I (id : M → M) := chartExtensions_of_smooth contMDiff_id
  have hc : ContinuousOn (fun x => h.ricciLength (χ.symm x)) W := by
    refine h.spatial.continuousOn_covariantNorm_chart b (A := h.ricciTensor) hχ
      inter_subset_left ?_
    intro i l
    have hcomp : ContinuousOn (fun x => Chart.ricci G x (b (l 0)) (b (l 1))) W :=
      (((hO.metric.smooth_ricci.clm_apply contDiffOn_const).clm_apply
        contDiffOn_const).continuousOn.mono inter_subset_right)
    refine hcomp.congr ?_
    intro x hx
    obtain ⟨q, hq, rfl⟩ := χ.surjOn hx.1
    have hq' : q ∈ (extChartAt I p).source := by rw [extChartAt_source]; exact hq
    have hqO : extChartAt I p q ∈ O := hx.2
    have he (v : E) : chartD I p q ((differential hχ hq).symm v) = v :=
      (differential hχ hq).apply_symm_apply v
    dsimp only
    rw [ricciTensor, Tensor.inChart_ofFormField b hχ h.ricciForm i l hx.1,
      coefficients_apply hχ hq, h.ricciForm_apply,
      h.spatial.ricciValue_on hatlas hO hq' hqO, he, he]
    rfl
  have hn := (χ.open_target.inter hO.metric.isOpen).mem_nhds hpW
  have ht := (hc.continuousAt hn).comp (χ.continuousAt hp)
  refine ht.congr_of_eventuallyEq ?_
  filter_upwards [χ.open_source.mem_nhds hp] with q hq
  exact congrArg h.ricciLength (χ.left_inv hq).symm

theorem ricciLength_bound (b : Frame h.spatial p)
    (he : ComponentEquations (h.ambientArray b) (curvature h.spatial b)
      (ricci h.spatial b) (h.kBlock b) (h.dkArray b) (h.spatial.scalar p)) :
    |h.ricciLength p| ≤ |h.ambientLength p| / 2 + h.kLength p ^ 2 := by
  rw [abs_of_nonneg (h.ricciLength_nonneg p), abs_of_nonneg (h.ambientLength_nonneg p),
    h.ricciLength_frame b, h.ambientLength_frame b, h.kLength_frame b]
  exact he.ricci_le

end Curvature.DivCurl.MaximalVacuum
