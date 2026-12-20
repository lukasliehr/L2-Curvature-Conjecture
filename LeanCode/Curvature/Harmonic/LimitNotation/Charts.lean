import Curvature.Harmonic.Restriction
import Curvature.Harmonic.TensorNorm

/-!
# Rescaled coordinates

Part 3, `st:harmonic-b:notation` (6). Keep the original open chart
source. In the new coordinates the inverse chart has derivative equal
to the old one applied to the vector multiplied by the length scale.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.LimitNotation
open Atlas
local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M]
    {χ : OpenPartialHomeomorph M X} {r : ℝ} (hr : 0 < r)

def rescaledChart (χ : OpenPartialHomeomorph M X) (hr : 0 < r) : OpenPartialHomeomorph M X :=
  χ.trans (LinearEquiv.smulOfNeZero ℝ X r hr.ne').toContinuousLinearEquiv.symm.toHomeomorph.toOpenPartialHomeomorph

theorem rescaledChart_apply (χ : OpenPartialHomeomorph M X) (x : M) :
    rescaledChart χ hr x = r⁻¹ • χ x := rfl

theorem rescaledChart_symm (χ : OpenPartialHomeomorph M X) (y : X) :
    (rescaledChart χ hr).symm y = χ.symm (r • y) := rfl

theorem rescaledChart_source (χ : OpenPartialHomeomorph M X) :
    (rescaledChart χ hr).source = χ.source := by
  ext x
  exact and_iff_left (mem_univ _)

theorem rescaledChart_target (χ : OpenPartialHomeomorph M X) :
    (rescaledChart χ hr).target = (fun z => r • z) ⁻¹' χ.target := by
  ext x
  exact and_iff_right (mem_univ _)

theorem rescaledChart_image (χ : OpenPartialHomeomorph M X) :
    (rescaledChart χ hr).target = (fun y => r⁻¹ • y) '' χ.target := by
  rw [rescaledChart_target]
  ext z
  exact ⟨fun hz => ⟨r • z,hz,inv_smul_smul₀ hr.ne' z⟩,
    by rintro ⟨y,hy,rfl⟩; simpa [smul_inv_smul₀ hr.ne'] using hy⟩

variable [ChartedSpace X M] [IsManifold I ∞ M]

theorem rescaledChart_atlas (hχ : χ ∈ maximalAtlas I ∞ M) :
    rescaledChart χ hr ∈ maximalAtlas I ∞ M := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  constructor
  · have hs : ContMDiff I I ∞ (fun z : X => r⁻¹ • z) :=
      contMDiff_iff_contDiff.mpr (contDiff_id.const_smul _)
    exact hs.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hχ).mono (fun _ hx => hx.1))
  · have hs : ContMDiff I I ∞ (fun z : X => r • z) :=
      contMDiff_iff_contDiff.mpr (contDiff_id.const_smul _)
    exact (contMDiffOn_symm_of_mem_maximalAtlas hχ).comp hs.contMDiffOn (fun _ hz => hz.2)

private theorem inverse_differential (hχ : χ ∈ maximalAtlas I ∞ M) {p : M}
    (hp : p ∈ (rescaledChart χ hr).source) (v : X) :
    (differential (rescaledChart_atlas hr hχ) hp).symm v =
      r • (differential hχ hp.1).symm v := by
  let ψ := rescaledChart χ hr
  have he : χ ∘ ψ.symm =ᶠ[𝓝 (ψ p)] (fun z => r • z) := by
    filter_upwards [ψ.open_target.eventually_mem (ψ.map_source hp)] with z hz
    exact χ.right_inv hz.2
  have hd : fderiv ℝ (χ ∘ ψ.symm) (ψ p) = r • ContinuousLinearMap.id ℝ X := by
    rw [he.fderiv_eq]
    exact (r • ContinuousLinearMap.id ℝ X).hasFDerivAt.fderiv
  apply (differential hχ hp.1).injective
  rw [← transition_apply (rescaledChart_atlas hr hχ) hp hχ hp.1, hd,
    map_smul, ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem rescaled_coefficients (hχ : χ ∈ maximalAtlas I ∞ M) (g : BilinearField I M)
    {z : X} (hz : z ∈ (rescaledChart χ hr).target) :
    coefficients (rescaledChart χ hr) ((r^2)⁻¹ • g) z = coefficients χ g (r • z) := by
  obtain ⟨p,hp,rfl⟩ := (rescaledChart χ hr).surjOn hz
  ext v w
  rw [coefficients_apply (rescaledChart_atlas hr hχ) hp, inverse_differential hr hχ,
    inverse_differential hr hχ, rescaledChart_apply, smul_inv_smul₀ hr.ne',
    coefficients_apply hχ hp.1]
  change (r ^ 2)⁻¹ * g p (r • _) (r • _) = _
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

theorem rescaled_metricMatrix (hχ : χ ∈ maximalAtlas I ∞ M) (g : BilinearField I M)
    {z : X} (hz : z ∈ (rescaledChart χ hr).target) :
    metricMatrix (rescaledChart χ hr) ((r^2)⁻¹ • g) z = metricMatrix χ g (r • z) := by
  rw [metricMatrix, metricMatrix, rescaled_coefficients hr hχ g hz]

theorem rescaled_second_components (hχ : χ ∈ maximalAtlas I ∞ M) (k : Tensor.Field X M 0 2)
    {z : X} (hz : z ∈ (rescaledChart χ hr).target) (i : Fin 0 → Fin 3) (j : Fin 2 → Fin 3) :
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    Tensor.inChart b (rescaledChart χ hr) (r⁻¹ • k) i j z =
      r * Tensor.inChart b χ k i j (r • z) := by
  intro b
  obtain ⟨p,hp,rfl⟩ := (rescaledChart χ hr).surjOn hz
  letI := tangent_finite I p
  rw [Tensor.inChart_apply b (rescaledChart_atlas hr hχ) hp,
    rescaledChart_apply, smul_inv_smul₀ hr.ne', Tensor.inChart_apply b hχ hp.1,
    Pi.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    Tensor.components_eq_evaluate, Tensor.components_eq_evaluate,
    ← Tensor.covariant_apply, ← Tensor.covariant_apply]
  have he : coordinateBasis (rescaledChart_atlas hr hχ) hp b ∘ j =
      fun l => r • (coordinateBasis hχ hp.1 b ∘ j) l :=
    funext fun l => inverse_differential hr hχ hp (b (j l))
  rw [he, MultilinearMap.map_smul_univ, smul_eq_mul]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp

end Curvature.Harmonic.LimitNotation
