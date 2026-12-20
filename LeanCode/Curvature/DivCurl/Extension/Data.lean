import Curvature.DivCurl.Extension.Ambient
import Curvature.Hypersurface.Basic
import Curvature.Tensor.Derivative.Field

/-!
# The open neighbourhood and the chosen normal

For Lemma 135.7 (`st:fm206-1:boundary-geometry`), retain the same
extension, normal, local diffeomorphism and preimage patch throughout
the computation. The product coordinates have the spatial indices
first and the normal coordinate last.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

open Chart Atlas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)
    {p q : M}

local notation "I" => 𝓘(ℝ, E)

def collarMap (_h : MaximalVacuum (E := E) g j T o) (p : M) : E × ℝ → F :=
  Collar.map (position J j (chartAt E p) (j p)) (normalCoord J T (chartAt E p) (j p))

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem collar_position (hq : q ∈ (chartAt E p).source) :
    h.collarMap p (chartAt E p q, 0) = extChartAt J (j p) (j q) := by
  rw [collarMap, Collar.map_zero, position_apply hq]

theorem collar_deriv (hq : q ∈ (chartAt E p).source)
    (hj : j q ∈ (extChartAt J (j p)).source) (u : TangentSpace I q) (t : ℝ) :
    fderiv ℝ (h.collarMap p) (chartAt E p q, 0)
      (differential (chart_mem_maximalAtlas («I» := I) p) hq u, t) =
      chartD J (j p) (j q) (mfderiv I J j q u + t • T q) := by
  have hc := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have ho := (h.patch_open (chartAt E p) (j p)).mem_nhds (mem_patch hq hj)
  have hf := ((h.position_smooth hc _).contDiffAt ho).differentiableAt (by simp)
  have hn := ((h.normalCoord_smooth hc _).contDiffAt ho).differentiableAt (by simp)
  rw [collarMap, Collar.deriv_zero hf hn, h.position_deriv hc hq hj, normalCoord_apply hq,
    map_add, map_smul]

theorem collar_injective (p : M) :
    Function.Injective (fderiv ℝ (h.collarMap p) (chartAt E p p, 0)) := by
  have hp := mem_chart_source E p
  have hj := mem_extChartAt_source («I» := J) (j p)
  let e := differential (chart_mem_maximalAtlas («I» := I) p) hp
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ (h.collarMap p) _).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨x, t⟩ hx
  obtain ⟨u, rfl⟩ := e.surjective x
  change fderiv ℝ (h.collarMap p) (chartAt E p p, 0) (e u, t) = 0 at hx
  have he := (chartD_invertible J hj).injective
    ((h.collar_deriv hp hj u t).symm.trans (hx.trans (map_zero _).symm))
  have hz := congrArg (g (j p) (T p)) he
  rw [map_add, map_smul, h.normal, h.unit, map_zero, smul_eq_mul] at hz
  have ht : t = 0 := by linarith
  rw [ht, zero_smul, add_zero] at he
  have hu := h.immersion p (he.trans (map_zero _).symm)
  simp [ht, hu]

/-- Data of a single compatible open extension and its straightening. -/
structure Extension (p : M) where
  domain : Set F
  metric : F → Form F
  rep : MetricRepresentative J g (j p) (j p) metric domain
  signature : ∀ y ∈ domain, ∃ B : Basis Slot ℝ F,
    Observer.LorentzFrame (metric y).toBilinForm B 0
  chart : OpenPartialHomeomorph (E × ℝ) F
  chart_eq : ⇑chart = h.collarMap p
  center : (chartAt E p p, 0) ∈ chart.source
  subset : chart.source ⊆ Prod.fst ⁻¹' patch J j (chartAt E p) (j p)
  inverse_smooth : ContDiffOn ℝ ∞ chart.symm chart.target
  pull : MetricPullbackOn (h.collarMap p) (Collar.pulled (h.collarMap p) metric) metric
    chart.source chart.source domain

theorem local_extension (p : M) : Nonempty (h.Extension p) := by
  obtain ⟨V, G, A, hs⟩ := h.lorentzian_extension p
  have hc := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have ho := (h.patch_open (chartAt E p) (j p)).preimage
    (continuous_fst (Y := ℝ))
  have hdim : finrank ℝ (E × ℝ) = finrank ℝ F := by
    rw [Module.finrank_prod, h.spatial_dim, h.ambient_dim, Module.finrank_self]
  have hm : h.collarMap p (chartAt E p p, 0) ∈ V := by
    rw [h.collar_position (mem_chart_source E p)]
    exact A.mem
  obtain ⟨e, he, hx, hu, hi, hP⟩ := Collar.local_pullback hdim A.metric ho
    (Collar.smooth (h.position_smooth hc (j p)) (h.normalCoord_smooth hc (j p)))
    (mem_patch (mem_chart_source E p) A.source) hm (h.collar_injective p)
  exact ⟨⟨V, G, A, hs, e, he, hx, hu, hi, hP⟩⟩

end Curvature.DivCurl.MaximalVacuum
