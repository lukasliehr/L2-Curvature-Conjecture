import Curvature.Harmonic.LimitNotation
import Curvature.Harmonic.ChartBounds.Coordinates

/-!
# A centred coordinate chart with identity metric at its centre

Step 1 of `sc:harmonic:positive-radius`. Use a basis orthonormal for
the metric at a single point. The coordinate change is the composition
of a translation and a fixed linear isomorphism. The construction is
local to the point, including on a disconnected manifold.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.PositiveRadius

open Atlas LimitNotation
local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {p : M} {χ : OpenPartialHomeomorph M X}

private def centredAt (χ : OpenPartialHomeomorph M X) (p : M) (P : X ≃L[ℝ] X) :=
  χ.trans ((Homeomorph.subRight (χ p)).trans P.symm.toHomeomorph).toOpenPartialHomeomorph

private theorem centredAt_atlas (hχ : χ ∈ maximalAtlas I ∞ M) (p : M) (P : X ≃L[ℝ] X) :
    centredAt χ p P ∈ maximalAtlas I ∞ M := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  constructor
  · have hs : ContMDiff I I ∞ (fun z : X => P.symm (z - χ p)) :=
      contMDiff_iff_contDiff.mpr (P.symm.contDiff.comp (contDiff_id.sub contDiff_const))
    exact hs.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hχ).mono fun _ hz => hz.1)
  · have hs : ContMDiff I I ∞ (fun z : X => P z + χ p) :=
      contMDiff_iff_contDiff.mpr (P.contDiff.add contDiff_const)
    exact (contMDiffOn_symm_of_mem_maximalAtlas hχ).comp hs.contMDiffOn fun _ hz => hz.2

theorem centered_chart (hg : IsRiemannian I g) (p : M) :
    ∃ χ : OpenPartialHomeomorph M X, χ ∈ maximalAtlas I ∞ M ∧ p ∈ χ.source ∧
      χ p = 0 ∧ metricMatrix χ g 0 = 1 := by
  let ξ := chartAt X p
  have hξ : ξ ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hp : p ∈ ξ.source := mem_chart_source _ _
  let B := coefficients ξ g (ξ p)
  have hB (v : X) (hv : v ≠ 0) : 0 < B v v := by
    rw [show B = _ from rfl, coefficients_apply hξ hp]
    exact hg.positive _ _ ((map_ne_zero_iff _ (differential hξ hp).symm.injective).mpr hv)
  obtain ⟨b,hb⟩ := exists_ortho_frame (B := B.toBilinForm)
    ((hg.chart_metric hξ).symm _ (ξ.map_source hp)) hB (by simp [X] : Module.finrank ℝ X = 3)
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let P := (e.equiv b (Equiv.refl _)).toContinuousLinearEquiv
  have hP (i : Fin 3) : P (Sobolev.axis i) = b i := by
    have he : Sobolev.axis i = e i := by simp [e, Sobolev.axis]
    rw [he]
    exact e.equiv_apply i b (Equiv.refl _)
  let χ := centredAt ξ p P
  have ha := centredAt_atlas hξ p P
  have hpc : p ∈ χ.source := ⟨hp,mem_univ _⟩
  have hc : χ p = 0 := by
    change P.symm (ξ p - ξ p) = 0
    rw [sub_self, map_zero]
  have he : ξ ∘ χ.symm =ᶠ[𝓝 (χ p)] fun z => P z + ξ p := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hpc)] with y hy
    exact ξ.right_inv hy.2
  have hd : fderiv ℝ (ξ ∘ χ.symm) (χ p) = P.toContinuousLinearMap := by
    rw [he.fderiv_eq]
    exact (P.hasFDerivAt.add_const (ξ p)).fderiv
  refine ⟨χ, ha, hpc, hc, ?_⟩
  ext i j
  rw [← hc, metricMatrix, Matrix.of_apply, coefficients_transition ha hpc hξ hp, hd]
  change B (P (Sobolev.axis i)) (P (Sobolev.axis j)) = _
  rw [hP, hP, Matrix.one_apply]
  exact hb i j

/-- Restrict on the target. Neither the map nor the differential of
the inverse is changed. -/
def fourChart (χ : OpenPartialHomeomorph M X) {r : ℝ} (hr : 0 < r) :=
  ((rescaledChart χ hr).symm.restrOpen (ball 0 4) isOpen_ball).symm

theorem fourChart_atlas (hχ : χ ∈ maximalAtlas I ∞ M) {r : ℝ} (hr : 0 < r) :
    fourChart χ hr ∈ maximalAtlas I ∞ M := by
  have h := rescaledChart_atlas hr hχ
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  exact ⟨(contMDiffOn_of_mem_maximalAtlas h).mono fun _ hx => hx.1,
    (contMDiffOn_symm_of_mem_maximalAtlas h).mono fun _ hx => hx.1⟩

omit [ChartedSpace X M] [IsManifold I ∞ M] in
theorem fourChart_domain (hp : p ∈ χ.source) (hc : χ p = 0) {r : ℝ} (hr : 0 < r) :
    p ∈ (fourChart χ hr).source ∧ fourChart χ hr p = 0 := by
  have he : rescaledChart χ hr p = 0 := by rw [rescaledChart_apply, hc, smul_zero]
  exact ⟨⟨(rescaledChart_source hr χ).symm.subset hp,
    show rescaledChart χ hr p ∈ ball (0 : X) 4 by rw [he]; exact mem_ball_self (by norm_num)⟩, he⟩

theorem fourChart_metric (hχ : χ ∈ maximalAtlas I ∞ M) (g : BilinearField I M)
    {r : ℝ} (hr : 0 < r) (ht : ∀ x ∈ ball (0 : X) 4, r • x ∈ χ.target) :
    (fourChart χ hr).target = ball 0 4 ∧
      EqOn (metricMatrix (fourChart χ hr) ((r^2)⁻¹ • g)) (fun x => metricMatrix χ g (r • x))
        (ball 0 4) := by
  have hi : ball 0 4 ⊆ (rescaledChart χ hr).target := by
    rw [rescaledChart_target]
    exact fun x hx => ht x hx
  exact ⟨inter_eq_right.mpr hi, fun _ hx => rescaled_metricMatrix hr hχ g (hi hx)⟩

end Curvature.Harmonic.PositiveRadius
