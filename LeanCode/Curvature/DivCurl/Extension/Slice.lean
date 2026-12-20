import Curvature.DivCurl.Extension.Data

/-!
# The same spatial geometry in the extended chart

The flat inclusion is `x ↦ (x,0)` and the normal is the constant last
coordinate vector. The actual spatial coordinates have not changed.
The pulled-back metric, normal derivative and second form all use
the same extension from Lemma 135.7 (`st:fm206-1:boundary-geometry`).
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.MaximalVacuum.Extension

open Chart Atlas Hypersurface

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} {h : MaximalVacuum (E := E) g j T o}
    {p q : M} (A : h.Extension p)

local notation "I" => 𝓘(ℝ, E)
local notation "χ" => chartAt E p
local notation "hχ" => chart_mem_maximalAtlas («I» := 𝓘(ℝ, E)) (n := ∞) p

/-- The spatial patch is the preimage of the open diffeomorphism domain. -/
def region : Set E := {x | (x, (0 : ℝ)) ∈ A.chart.source}

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem region_open : IsOpen A.region :=
  A.chart.open_source.preimage (continuous_id.prodMk continuous_const)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem region_subset : A.region ⊆ patch J j χ (j p) :=
  fun x hx => A.subset (a := (x, 0)) hx

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem point {x : E} (hx : x ∈ A.region) :
    ∃ q : M, q ∈ (χ).source ∧ j q ∈ (extChartAt J (j p)).source ∧ χ q = x := by
  have hm := A.region_subset hx
  obtain ⟨q, hq, rfl⟩ := (χ).surjOn hm.1
  refine ⟨q, hq, ?_, rfl⟩
  have hh : j ((χ).symm (χ q)) ∈ (extChartAt J (j p)).source := hm.2
  rwa [(χ).left_inv hq] at hh

def productMetric : E × ℝ → Form (E × ℝ) := Collar.pulled (h.collarMap p) A.metric

theorem metric_apply (hq : q ∈ (χ).source) (hj : j q ∈ (extChartAt J (j p)).source)
    (hy : χ q ∈ A.region) (u v : TangentSpace I q) (t r : ℝ) :
    A.productMetric (χ q, 0) (differential hχ hq u, t) (differential hχ hq v, r) =
      g (j q) (mfderiv I J j q u + t • T q) (mfderiv I J j q v + r • T q) := by
  have hm := A.pull.mapsTo (x := (χ q, 0)) hy
  rw [h.collar_position hq] at hm
  rw [productMetric, A.pull.metric _ hy, h.collar_position hq,
    h.collar_deriv hq hj, h.collar_deriv hq hj, A.rep.eval hj hm]

/-- Every hypersurface equation uses the same inclusion and unit normal. -/
def slice : Slice E (E × ℝ) where
  U := A.region
  V := A.chart.source
  L := ContinuousLinearMap.inl ℝ E ℝ
  g := A.productMetric
  h := coefficients χ (inducedField I J j g)
  N := fun _ => (0, 1)
  ε := -1
  sign := by norm_num
  codim := by rw [Module.finrank_prod, Module.finrank_self]
  ambient := A.pull.source
  metric := (h.spatial.toSmoothMetric.chart_metric hχ).mono A.region_open
    (fun _ hx => (A.region_subset hx).1)
  maps := fun _ hx => hx
  injective := fun _ _ he => congrArg Prod.fst he
  positive := by
    intro x hx u hu
    obtain ⟨q, hq, _, rfl⟩ := A.point hx
    rw [coefficients_apply hχ hq]
    exact h.positive q _ ((map_ne_zero_iff _ (differential hχ hq).symm.injective).mpr hu)
  smooth := contDiffOn_const
  unit := by
    intro x hx
    obtain ⟨q, hq, hj, rfl⟩ := A.point hx
    simpa only [map_zero, one_smul, zero_add, h.unit] using! A.metric_apply hq hj hx 0 0 1 1
  normal := by
    intro x hx u
    obtain ⟨q, hq, hj, rfl⟩ := A.point hx
    obtain ⟨u, rfl⟩ := (differential hχ hq).surjective u
    simpa only [map_zero, one_smul, zero_smul, zero_add, add_zero, h.normal] using!
      A.metric_apply hq hj hx 0 u 1 0
  induced := by
    intro x hx u v
    obtain ⟨q, hq, hj, rfl⟩ := A.point hx
    obtain ⟨u, rfl⟩ := (differential hχ hq).surjective u
    obtain ⟨v, rfl⟩ := (differential hχ hq).surjective v
    rw [coefficients_apply hχ hq, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    simpa only [zero_smul, add_zero] using! (A.metric_apply hq hj hx u v 0 0).symm

theorem tangent_deriv {x : E} (hx : x ∈ A.region) (u : E) :
    fderiv ℝ (h.collarMap p) (x, 0) (u, 0) =
      fderiv ℝ (position J j χ (j p)) x u := by
  have ho := (h.patch_open χ (j p)).mem_nhds (A.region_subset hx)
  have hf := ((h.position_smooth hχ _).contDiffAt ho).differentiableAt (by simp)
  have hn := ((h.normalCoord_smooth hχ _).contDiffAt ho).differentiableAt (by simp)
  rw [collarMap, Collar.deriv_zero hf hn, zero_smul, add_zero]

theorem normal_deriv {x : E} (hx : x ∈ A.region) (u : E) :
    fderiv ℝ (h.collarMap p) (x, 0) (A.slice.normalD x u) =
      normalD A.metric (position J j χ (j p)) (normalCoord J T χ (j p)) x u := by
  have he : A.slice.normalD x u = christoffel A.productMetric (x, 0) (u, 0) (0, 1) := by
    rw [Slice.normalD_apply, Slice.along]
    change fderiv ℝ (fun _ : E => ((0 : E), (1 : ℝ))) x u + _ = _
    rw [fderiv_const_apply, zero_apply, zero_add]
    rfl
  rw [he]
  exact Collar.transverse_along A.pull hx u

theorem second : EqOn A.slice.b (coefficients χ h.k) A.region := by
  intro x hx
  obtain ⟨q, hq, hj, rfl⟩ := A.point hx
  have hm := A.pull.mapsTo (x := (χ q, 0)) hx
  rw [h.collar_position hq] at hm
  have hg : MetricRepresentative J g (j p) (j q) A.metric A.domain :=
    ⟨hj, hm, A.rep.metric, A.rep.agrees⟩
  ext u v
  rw [h.second_chart hχ hq hg, Slice.b_apply]
  change -1 * Collar.pulled (h.collarMap p) A.metric (χ q, 0)
    (A.slice.normalD (χ q) u) (v, 0) = _
  rw [A.pull.metric _ hx, A.normal_deriv hx, A.tangent_deriv hx, neg_one_mul,
    h.collar_position hq, position_apply hq]

end Curvature.DivCurl.MaximalVacuum.Extension
