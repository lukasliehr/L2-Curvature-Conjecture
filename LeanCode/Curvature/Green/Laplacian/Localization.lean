import Curvature.Calculus.ZeroExtension
import Curvature.Green.Conventions.Test
import Curvature.Green.Laplacian.Gradient
import Curvature.Measure.Divergence

/-!
# Localization for scalar tests on an open manifold subset

Zero extension is applied only to the compact test. The C² function
is multiplied by a smooth cutoff equal to one near the support of
that extension. The resulting derivatives agree there by locality.

See `st:green:conventions`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Green

open Atlas Chart
open Harmonic (X laplacian)
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {χ : OpenPartialHomeomorph M X} {p : M} {f : M → ℝ} {U : Set M}
    {g : BilinearField I M} [Fintype ι] [DecidableEq ι]

variable {ψ : M → ℝ} {k : ℕ∞ω}

omit [IsManifold I ∞ M] [ChartedSpace X M] in
theorem indicator_germ (ho : IsOpen U) (hp : p ∈ U) :
    U.indicator ψ =ᶠ[𝓝 p] ψ :=
  (ho.eventually_mem hp).mono fun _ hz => indicator_of_mem hz ψ

omit [IsManifold I ∞ M] in
theorem Test.indicator [T2Space M] (hψ : Test U k ψ) (ho : IsOpen U) :
    ContMDiff I R k (U.indicator ψ) ∧ HasCompactSupport (U.indicator ψ) ∧
      tsupport (U.indicator ψ) ⊆ U :=
  smooth_zero_extension ho hψ.1 hψ.2

theorem localize₂ [T2Space M] [SecondCountableTopology M] {K : Set M}
    (ho : IsOpen U) (hf : ContMDiffOn I R 2 f U) (hK : IsCompact K) (hs : K ⊆ U) :
    ∃ F : M → ℝ, ContMDiff I R 2 F ∧ HasCompactSupport F ∧ tsupport F ⊆ U ∧
      ∀ p ∈ K, F =ᶠ[𝓝 p] f := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace X M
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK ho hs
  obtain ⟨ρ,hρ,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hK.isClosed hKL
  obtain ⟨W,hw,hm,he⟩ := mem_nhdsSet_iff_exists.mp hρ
  let F := fun x => ρ x * f x
  have hsub : tsupport F ⊆ L := closure_minimal (Function.support_subset_iff'.mpr
    (fun x hx => by rw [show F x = ρ x * f x from rfl,hz x hx,zero_mul])) hL.isClosed
  refine ⟨F,fun x => ?_,hL.of_isClosed_subset (isClosed_tsupport _) hsub,hsub.trans hLU,?_⟩
  · by_cases hx : x ∈ U
    · exact ((ρ.contMDiff x).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).mul
        (hf.contMDiffAt (ho.mem_nhds hx))
    · exact contMDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hLU (hsub h))))
  · intro p hp
    filter_upwards [hw.eventually_mem (hm hp)] with x hx
    exact (congrArg (· * f x) (show ρ x = 1 from he hx)).trans (one_mul _)

theorem laplacian_germ (hg : IsRiemannian I g) {F : M → ℝ}
    (ho : IsOpen U) (hf : ContMDiffOn I R 2 f U) (hu : p ∈ U)
    (hF : ContMDiff I R 2 F) (he : F =ᶠ[𝓝 p] f) :
    laplacian hg F p = laplacian hg f p := by
  let χ := chartAt X p
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hp := mem_chart_source X p
  have her : F ∘ χ.symm =ᶠ[𝓝 (χ p)] f ∘ χ.symm := by
    have hm := (χ.continuousAt_symm (χ.map_source hp)).tendsto
    rw [χ.left_inv hp] at hm
    exact he.comp_tendsto hm
  rw [laplace_chart₂ hg hχ hp ho hF.contMDiffOn hu,laplace_chart₂ hg hχ hp ho hf hu]
  have hd := her.fderiv (𝕜 := ℝ)
  rw [scalarLaplace,scalarLaplace,metricTrace,metricTrace,scalarHessian,scalarHessian,
    oneFormD,oneFormD,hd.eq_of_nhds,hd.fderiv_eq (𝕜 := ℝ)]

end Curvature.Green
