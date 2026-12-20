import Curvature.Hypersurface.Adapted

/-!
# Local extensions and the derivative along an inclusion

An extension of an ambient section along the embedding can be constructed
in adapted coordinates by a continuous linear left inverse. The value of
the covariant derivative agrees with that of every such extension.
-/

open Filter Module Set IsManifold Manifold Bundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Hypersurface

open Chart Atlas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    [FiniteDimensional ℝ F]
    {j : M → N} {g : BilinearField 𝓘(ℝ, F) N} {p : M}

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

variable {Y : ∀ r : M, TangentSpace 𝓘(ℝ, F) (j r)} {Z : TangentField F N}

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem derivativeAlong_extension (hg : SmoothMetric J g) (hj : MDifferentiableAt I J j p)
    (hz : MDifferentiableAt J (J).tangent (T% Z) (j p))
    (he : ∀ᶠ r in 𝓝 p, Y r = Z (j r)) (u : TangentSpace I p) :
    derivativeAlong I J hg j Y p u = hg.vectorDerivative Z (j p) (mfderiv I J j p u) := by
  let A (q : M) : F := chartD J (j p) (j q) (Y q)
  let c := extChartAt J (j p)
  let B := vectorEntry J (j p) Z
  have hp := mem_extChartAt_source («I» := J) (j p)
  have ht := mem_extChartAt_target («I» := J) (j p)
  have hc : MDifferentiableAt J 𝓘(ℝ, F) c (j p) := mdifferentiableAt_extChartAt (mem_chart_source F (j p))
  have hB : DifferentiableAt ℝ B (c (j p)) := by
    have hχ := chart_mem_maximalAtlas («I» := J) (n := ∞) (j p)
    have hχp := mem_chart_source F (j p)
    have hi := differentiableAt_vectorCoords hχ hχp hz
    refine hi.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_target («I» := J) (j p)).mem_nhds ht] with x hx
    obtain ⟨q, hq, rfl⟩ := c.surjOn hx
    rw [show B (c q) = _ from vectorEntry_apply hq Z]
    exact (vectorCoords_apply hχ (by rwa [← extChartAt_source J] : q ∈
      (chartAt F (j p)).source) Z).symm
  have ha : A =ᶠ[𝓝 p] B ∘ c ∘ j := by
    filter_upwards [he, hj.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source («I» := J) (j p)).mem_nhds hp)] with q hq hmem
    simp only [A, B, c, Function.comp_apply, hq, vectorEntry_apply hmem]
  have hD := ha.mfderiv_eq («I» := I) (I' := 𝓘(ℝ, F))
  have hd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) B ((c ∘ j) p) := hB.mdifferentiableAt
  rw [mfderiv_comp _ hd (hc.comp p hj), mfderiv_eq_fderiv, mfderiv_comp _ hc hj] at hD
  let D : TangentSpace I p →L[ℝ] F := mfderiv I 𝓘(ℝ, F) A p
  have heD : D = (fderiv ℝ B (c (j p))).comp ((chartD J (j p) (j p)).comp (mfderiv I J j p)) := hD
  change (chartD J (j p) (j p)).inverse (D u + christoffel (hg.representative (j p)) (c (j p))
    (chartD J (j p) (j p) (mfderiv I J j p u)) (A p)) = _
  rw [heD, show A p = _ from congrArg (chartD J (j p) (j p)) he.self_of_nhds]
  unfold SmoothMetric.vectorDerivative vectorDerivativeInChart
  rw [fderivWithin_of_mem_nhds ((isOpen_extChartAt_target («I» := J) (j p)).mem_nhds ht)]
  rfl

namespace Adapted

variable (A : Adapted E F j)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem local_extension (hp : p ∈ A.χ.source)
    (hy : ContDiffAt ℝ ∞ (A.coords Y) (A.χ p)) :
    ∃ Z : TangentField F N, ContMDiffAt J (J).tangent ∞ (T% Z) (j p) ∧
      ∀ᶠ r in 𝓝 p, Y r = Z (j r) := by
  obtain ⟨P, hP⟩ := A.L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr A.injective)
  let L : Lin F E := P.toContinuousLinearMap
  have hL (u : E) : L (A.L u) = u := DFunLike.congr_fun hP u
  let W := A.coords Y ∘ L
  let Z : TangentField F N := fun q => (mfderiv J J A.ψ q).inverse (W (A.ψ q))
  have hz (q : N) (hq : q ∈ A.ψ.source) :
      vectorCoords A.ψ Z (A.ψ q) = W (A.ψ q) := by
    rw [vectorCoords_apply A.hψ hq]
    exact (show (mfderiv J J A.ψ q).IsInvertible from ⟨differential A.hψ hq, rfl⟩).self_apply_inverse _
  refine ⟨Z, ?_, ?_⟩
  · apply (vectorCoords_regularAt_iff A.hψ (A.maps hp) (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).mp
    have hc : ContDiffAt ℝ ∞ W (A.ψ (j p)) :=
      ContDiffAt.comp _ (by rwa [A.coord p hp, hL]) L.contDiff.contDiffAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [A.ψ.open_target.mem_nhds (A.ψ.map_source (A.maps hp))] with x hx
    obtain ⟨q, hq, rfl⟩ := A.ψ.surjOn hx
    exact hz q hq
  · filter_upwards [A.χ.open_source.mem_nhds hp] with q hq
    apply (differential A.hψ (A.maps hq)).injective
    rw [← vectorCoords_apply A.hψ (A.maps hq) Z, hz _ (A.maps hq)]
    simp only [W, Function.comp_apply, A.coord q hq, hL, A.coords_apply hq]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem derivativeAlong_inChart (hg : SmoothMetric J g) (hj : IsSmoothEmbedding I J ∞ j)
    (hp : p ∈ A.χ.source) (hy : ContDiffAt ℝ ∞ (A.coords Y) (A.χ p))
    (u : TangentSpace I p) :
    differential A.hψ (A.maps hp) (derivativeAlong I J hg j Y p u) =
      fderiv ℝ (A.coords Y) (A.χ p) (differential A.hχ hp u) +
      christoffel (coefficients A.ψ g) (A.L (A.χ p)) (A.L (differential A.hχ hp u))
        (A.coords Y (A.χ p)) := by
  obtain ⟨Z, hz, he⟩ := A.local_extension hp hy
  have hd := hz.mdifferentiableAt (by simp)
  have hc : A.coords Y =ᶠ[𝓝 (A.χ p)] vectorCoords A.ψ Z ∘ A.L := by
    have ht := A.χ.continuousAt_symm (A.χ.map_source hp)
    have hy' : ∀ᶠ r in 𝓝 (A.χ.symm (A.χ p)), Y r = Z (j r) := by rwa [A.χ.left_inv hp]
    filter_upwards [A.χ.open_target.mem_nhds (A.χ.map_source hp), ht.tendsto.eventually hy']
      with x hx he'
    obtain ⟨q, hq, rfl⟩ := A.χ.surjOn hx
    rw [A.χ.left_inv hq] at he'
    rw [A.coords_apply hq, he', Function.comp_apply, ← A.coord q hq,
      vectorCoords_apply A.hψ (A.maps hq)]
  have hZ : DifferentiableAt ℝ (vectorCoords A.ψ Z) (A.L (A.χ p)) := by
    rw [← A.coord p hp]
    exact differentiableAt_vectorCoords A.hψ (A.maps hp) hd
  rw [derivativeAlong_extension hg (hj.contMDiff.mdifferentiable (by simp) p) hd he,
    hg.vectorDerivative_inChart A.hψ (A.maps hp) hd, A.differential_map hj hp,
    hc.fderiv_eq (𝕜 := ℝ), fderiv_comp _ hZ A.L.differentiableAt, A.L.fderiv,
    ContinuousLinearMap.comp_apply, A.coords_apply hp, he.self_of_nhds, A.coord p hp]

end Adapted
end Curvature.Hypersurface
