import Curvature.Terminal.Slots.Boundary.Collar
import Curvature.Hypersurface.Basic

/-!
# The induced metric and shape in the straightened chart

The constant normal in the product coordinates pushes forward to
the specified normal. Its covariant derivative and second form
agree on an open spatial patch, including where the embedding
touches the ambient boundary.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.Slots
open Harmonic (X)
open DivCurl
open DivCurl.MaximalVacuum (position normalCoord patch normalD position_apply
  normalCoord_apply mem_patch correction)
open Chart Atlas Hypersurface
open Tensor.WeightedContractions

local notation "I" => 𝓘(ℝ,X)
variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace X M] [ChartedSpace K N]
    [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N]

namespace Plaque

variable {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {h : Plaque g j T} {p q : M}

local notation "χ" => chartAt X p
local notation "hχ" => chart_mem_maximalAtlas («I» := I) (n := ∞) p

namespace Extension
variable (A : h.Extension p)

/-- The spatial patch is the preimage of the open diffeomorphism domain. -/
def region : Set X := {x | (x, (0 : ℝ)) ∈ A.chart.source}

omit [IsManifold 𝓘(ℝ, X) ∞ M] [IsManifold J ∞ N] in
theorem region_open : IsOpen A.region :=
  A.chart.open_source.preimage (continuous_id.prodMk continuous_const)

omit [IsManifold 𝓘(ℝ, X) ∞ M] [IsManifold J ∞ N] in
theorem region_subset : A.region ⊆ patch J j χ (j p) :=
  fun x hx => A.subset (a := (x, 0)) hx

omit [IsManifold 𝓘(ℝ, X) ∞ M] [IsManifold J ∞ N] in
theorem point {x : X} (hx : x ∈ A.region) :
    ∃ q : M, q ∈ (χ).source ∧ j q ∈ (extChartAt J (j p)).source ∧ χ q = x := by
  have hm := A.region_subset hx
  obtain ⟨q, hq, rfl⟩ := (χ).surjOn hm.1
  refine ⟨q, hq, ?_, rfl⟩
  have hh : j ((χ).symm (χ q)) ∈ (extChartAt J (j p)).source := hm.2
  rwa [(χ).left_inv hq] at hh

def productMetric : X × ℝ → Form (X × ℝ) := Collar.pulled (h.collarMap p) A.metric

theorem metric_apply (hq : q ∈ (χ).source) (hj : j q ∈ (extChartAt J (j p)).source)
    (hy : χ q ∈ A.region) (u v : TangentSpace I q) (t r : ℝ) :
    A.productMetric (χ q, 0) (differential hχ hq u, t) (differential hχ hq v, r) =
      g (j q) (mfderiv I J j q u + t • T q) (mfderiv I J j q v + r • T q) := by
  have hm := A.pull.mapsTo (x := (χ q, 0)) hy
  rw [h.collar_position hq] at hm
  rw [productMetric, A.pull.metric _ hy, h.collar_position hq,
    h.collar_deriv hq hj, h.collar_deriv hq hj, A.rep.eval hj hm]

/-- Every hypersurface equation uses the same inclusion and unit normal. -/
def slice : Slice X (X × ℝ) where
  U := A.region
  V := A.chart.source
  L := ContinuousLinearMap.inl ℝ X ℝ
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

theorem tangent_deriv {x : X} (hx : x ∈ A.region) (u : X) :
    fderiv ℝ (h.collarMap p) (x, 0) (u, 0) =
      fderiv ℝ (position J j χ (j p)) x u := by
  have ho := (h.patch_open χ (j p)).mem_nhds (A.region_subset hx)
  have hf := ((h.position_smooth hχ _).contDiffAt ho).differentiableAt (by simp)
  have hn := ((h.normalCoord_smooth hχ _).contDiffAt ho).differentiableAt (by simp)
  rw [collarMap, Collar.deriv_zero hf hn, zero_smul, add_zero]

theorem normal_deriv {x : X} (hx : x ∈ A.region) (u : X) :
    fderiv ℝ (h.collarMap p) (x, 0) (A.slice.normalD x u) =
      normalD A.metric (position J j χ (j p)) (normalCoord J T χ (j p)) x u := by
  have he : A.slice.normalD x u = christoffel A.productMetric (x, 0) (u, 0) (0, 1) := by
    rw [Slice.normalD_apply, Slice.along]
    change fderiv ℝ (fun _ : X => ((0 : X), (1 : ℝ))) x u + _ = _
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

local notation "Y" => position J j (chartAt X p) (j p)
local notation "Z" => normalCoord J T (chartAt X p) (j p)
omit [IsManifold 𝓘(ℝ, X) ∞ M] [IsManifold J ∞ N] in
theorem embedding : Topology.IsEmbedding (fun x : A.region => Y x) := by
  let L : A.region → A.chart.source := fun x => ⟨(x.val, 0), x.property⟩
  have hc : Continuous L := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hi : Topology.IsEmbedding L :=
    Topology.IsEmbedding.of_comp hc (continuous_fst.comp continuous_subtype_val)
      (show Topology.IsEmbedding (Subtype.val : A.region → X) from .subtypeVal)
  have he : (fun x : A.region => Y x) =
      Subtype.val ∘ A.chart.toHomeomorphSourceTarget ∘ L := by
    funext x
    change Y x = A.chart (x, 0)
    rw [A.chart_eq, collarMap, Collar.map_zero]
  rw [he]
  exact Topology.IsEmbedding.subtypeVal.comp (A.chart.toHomeomorphSourceTarget.isEmbedding.comp hi)

theorem immersion {x : X} (hx : x ∈ A.region) :
    Function.Injective (fderiv ℝ Y x) := by
  intro u v he
  rw [← A.tangent_deriv hx, ← A.tangent_deriv hx] at he
  exact congrArg Prod.fst (A.pull.injective hx he)

omit [IsManifold 𝓘(ℝ, X) ∞ M] [IsManifold J ∞ N] in
theorem in_domain : MapsTo Y A.region A.domain := by
  intro x hx
  have hm := A.pull.mapsTo (x := (x, 0)) hx
  rwa [collarMap, Collar.map_zero] at hm

end Extension
end Plaque
end Curvature.Terminal.Slots
