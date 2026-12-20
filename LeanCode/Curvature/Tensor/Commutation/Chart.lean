import Curvature.Tensor.Commutation.Action
import Curvature.Tensor.Derivative.Second
import Curvature.Geometry.GeometricCurvature

/-!
# Ordinary derivatives in the commutator calculation

Differentiate the connection and the components along the same line
in an arbitrary compatible chart. The line lies in the coordinate domain
only near zero, which is all that the derivative requires.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Tensor

open Atlas Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {p : M}
    {g : BilinearField 𝓘(ℝ, E) M} [Fintype ι] [DecidableEq ι] {r s : ℕ}
    {U : Set M} {F : Field E M r s} {b : Basis ι ℝ E}

local notation "I₀" => 𝓘(ℝ, E)

def gammaDerivative (b : Basis ι ℝ E) (g : BilinearField I₀ M) (χ : OpenPartialHomeomorph M E)
    (x u v : E) : Matrix ι ι ℝ :=
  frameMatrix b (fderiv ℝ (christoffel (coefficients χ g)) x u v)

def secondDirectional (b : Basis ι ℝ E) (χ : OpenPartialHomeomorph M E)
    (F : Field E M r s) (x u v : E) : Entries ι r s :=
  Matrix.of fun I J => fderiv ℝ (fderiv ℝ (inChart b χ F I J)) x u v

theorem gamma_jet (b : Basis ι ℝ E) (hg : SmoothMetric I₀ g)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hp : p ∈ χ.source) {c : ℝ → E} {u : E}
    (hc : HasDerivAt c u 0) (he : c 0 = χ p) (v : E) :
    MatrixJet (fun t => gamma b g χ (c t) v) (gamma b g χ (χ p) v)
      (gammaDerivative b g χ (χ p) u v) := by
  letI := FiniteDimensional.complete ℝ E
  have hn := χ.open_target.mem_nhds (show c 0 ∈ χ.target by rw [he]; exact χ.map_source hp)
  have hd := (((hg.chart_metric hχ).smooth_christoffel.contDiffAt hn).differentiableAt
    (by simp)).hasFDerivAt
  refine ⟨by rw [he], fun i j => ?_⟩
  have h := (hasFDerivAt_eval (hasFDerivAt_eval hd v) (b j)).comp_hasDerivAt 0 hc
  rw [he] at h
  simp only [gamma, gammaDerivative, frameMatrix_apply]
  exact (b.dualBasis i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem directional_jet (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hp : p ∈ χ.source)
    (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U) {c : ℝ → E} {u : E}
    (hc : HasDerivAt c u 0) (he : c 0 = χ p) (v : E) :
    MatrixJet (fun t => directional b χ F (c t) v) (directional b χ F (χ p) v)
      (secondDirectional b χ F (χ p) u v) := by
  have ho := χ.isOpen_inter_preimage_symm hU
  have hn := ho.mem_nhds (show c 0 ∈ χ.target ∩ χ.symm ⁻¹' U by
    rw [he]; exact ⟨χ.map_source hp, show χ.symm (χ p) ∈ U by rwa [χ.left_inv hp]⟩)
  refine ⟨by rw [he], fun I J => ?_⟩
  have hd := ((((hF χ hχ I J).fderiv_of_isOpen ho (m := ∞) (by simp)).contDiffAt hn).differentiableAt
    (by simp)).hasFDerivAt
  have h := (hasFDerivAt_eval hd v).comp_hasDerivAt 0 hc
  rw [he] at h
  exact h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem secondDirectional_symm (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hp : p ∈ χ.source)
    (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U) (u v : E) :
    secondDirectional b χ F (χ p) u v = secondDirectional b χ F (χ p) v u := by
  have hn := (χ.isOpen_inter_preimage_symm hU).mem_nhds
    (show χ p ∈ χ.target ∩ χ.symm ⁻¹' U from
      ⟨χ.map_source hp, show χ.symm (χ p) ∈ U by rwa [χ.left_inv hp]⟩)
  exact Matrix.ext fun I J => ((hF χ hχ I J).contDiffAt hn).isSymmSndFDerivAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) |>.eq u v

theorem directional_covAlong (hg : SmoothMetric I₀ g)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hp : p ∈ χ.source)
    (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U)
    (u v : E) (hv : SmoothOn (constantField χ v) U) :
    let x := χ p
    let W := chartArray b χ F x
    let P := directional b χ F x u
    let Δ := gamma b g χ x v
    let dΔ := gammaDerivative b g χ x u v
    directional b χ (covAlong b hg (constantField χ v) F) x u =
      secondDirectional b χ F x u v + (infinitesimal r dΔ * W + infinitesimal r Δ * P) -
        (P * infinitesimal s Δ + W * infinitesimal s dΔ) := by
  let c (t : ℝ) := χ p + t • u
  have hc : HasDerivAt c u 0 := by
    simpa [c] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add (χ p)
  have he : c 0 = χ p := by simp [c]
  have h := (gamma_jet b hg hχ hp hc he v).connection
    (chartArray_jet b hχ hU hF hp hu hc he) (directional_jet hχ hp hU hu hF hc he v)
  have H := chartArray_jet b hχ hU (smooth_covAlong hg hU hv hF) hp hu hc he
  refine (H.unique h ?_).2
  have hn : c 0 ∈ χ.target ∩ χ.symm ⁻¹' U := by
    rw [he]
    exact ⟨χ.map_source hp, show χ.symm (χ p) ∈ U by rwa [χ.left_inv hp]⟩
  filter_upwards [hc.continuousAt.eventually ((χ.isOpen_inter_preimage_symm hU).eventually_mem hn)]
    with t ht
  obtain ⟨q, hq, hq'⟩ := χ.surjOn ht.1
  have hqu : q ∈ U := by
    have H' : χ.symm (c t) ∈ U := ht.2
    rwa [← hq', χ.left_inv hq] at H'
  rw [← hq', covAlong_chartArray hg hχ hq hU hqu hF,
    constantField_coords hχ v (χ.map_source hq)]
  rfl

theorem covAlong_commutator (hg : SmoothMetric I₀ g)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hp : p ∈ χ.source)
    (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U)
    (u v : E) (hx : SmoothOn (constantField χ u) U) (hy : SmoothOn (constantField χ v) U) :
    let X := constantField χ u
    let Y := constantField χ v
    let x := χ p
    chartArray b χ (covAlong b hg X (covAlong b hg Y F)) x -
      chartArray b χ (covAlong b hg Y (covAlong b hg X F)) x =
    curvatureAction (gammaDerivative b g χ x u v - gammaDerivative b g χ x v u +
      (gamma b g χ x u * gamma b g χ x v - gamma b g χ x v * gamma b g χ x u))
      (chartArray b χ F x) := by
  dsimp only
  rw [covAlong_chartArray hg hχ hp hU hu (smooth_covAlong hg hU hy hF),
    covAlong_chartArray hg hχ hp hU hu (smooth_covAlong hg hU hx hF),
    constantField_coords hχ u (χ.map_source hp), constantField_coords hχ v (χ.map_source hp)]
  unfold covarAt
  rw [directional_covAlong hg hχ hp hU hu hF u v hy,
    directional_covAlong hg hχ hp hU hu hF v u hx,
    secondDirectional_symm hχ hp hU hu hF v u,
    covAlong_chartArray hg hχ hp hU hu hF, covAlong_chartArray hg hχ hp hU hu hF,
    constantField_coords hχ u (χ.map_source hp), constantField_coords hχ v (χ.map_source hp)]
  exact covar_commutator _ _ _ _ _ _ _ _

end Curvature.Tensor
