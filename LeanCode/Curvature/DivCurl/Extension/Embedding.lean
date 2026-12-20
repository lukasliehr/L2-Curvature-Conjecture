import Curvature.DivCurl.Extension.Slice

/-!
# The same embedding, metric and second form in the open chart

The local inverse on the product neighbourhood from Lemma 135.7
(`st:fm206-1:boundary-geometry`) restricts to a continuous inverse on
the image of height zero. No extension of the hypersurface's normal
field away from the hypersurface is used to calculate its second form.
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
    {o : TimeOrientation J g} {h : MaximalVacuum (E := E) g j T o} {p : M}

local notation "I" => 𝓘(ℝ, E)
local notation "χ" => chartAt E p
local notation "Y" => position J j (chartAt E p) (j p)
local notation "Z" => normalCoord J T (chartAt E p) (j p)

namespace Extension

variable (A : h.Extension p)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem embedding : Topology.IsEmbedding (fun x : A.region => Y x) := by
  let L : A.region → A.chart.source := fun x => ⟨(x.val, 0), x.property⟩
  have hc : Continuous L := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hi : Topology.IsEmbedding L :=
    Topology.IsEmbedding.of_comp hc (continuous_fst.comp continuous_subtype_val)
      (show Topology.IsEmbedding (Subtype.val : A.region → E) from .subtypeVal)
  have he : (fun x : A.region => Y x) =
      Subtype.val ∘ A.chart.toHomeomorphSourceTarget ∘ L := by
    funext x
    change Y x = A.chart (x, 0)
    rw [A.chart_eq, collarMap, Collar.map_zero]
  rw [he]
  exact Topology.IsEmbedding.subtypeVal.comp (A.chart.toHomeomorphSourceTarget.isEmbedding.comp hi)

theorem immersion {x : E} (hx : x ∈ A.region) :
    Function.Injective (fderiv ℝ Y x) := by
  intro u v he
  rw [← A.tangent_deriv hx, ← A.tangent_deriv hx] at he
  exact congrArg Prod.fst (A.pull.injective hx he)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem in_domain : MapsTo Y A.region A.domain := by
  intro x hx
  have hm := A.pull.mapsTo (x := (x, 0)) hx
  rwa [collarMap, Collar.map_zero] at hm

/-- Agreement of the induced metric, the given normal and the second
fundamental form, all along the same embedded patch. -/
theorem identities {x : E} (hx : x ∈ A.region) :
    (∀ u v, A.metric (Y x) (fderiv ℝ Y x u) (fderiv ℝ Y x v) =
      coefficients χ (inducedField I J j g) x u v) ∧
    A.metric (Y x) (Z x) (Z x) = -1 ∧
    (∀ u, A.metric (Y x) (Z x) (fderiv ℝ Y x u) = 0) ∧
    ∀ u v, coefficients χ h.k x u v =
      -A.metric (Y x) (normalD A.metric Y Z x u) (fderiv ℝ Y x v) := by
  obtain ⟨q, hq, hj, rfl⟩ := A.point hx
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hm := A.in_domain hx
  rw [position_apply hq] at hm
  have B : MetricRepresentative J g (j p) (j q) A.metric A.domain :=
    ⟨hj, hm, A.rep.metric, A.rep.agrees⟩
  refine ⟨?_, ?_, ?_, h.second_chart hχ hq B⟩
  · intro u v
    obtain ⟨u, rfl⟩ := (differential hχ hq).surjective u
    obtain ⟨v, rfl⟩ := (differential hχ hq).surjective v
    rw [position_apply hq, h.position_deriv hχ hq hj, h.position_deriv hχ hq hj,
      A.rep.eval hj hm, coefficients_apply hχ hq, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply, inducedField_apply]
  · rw [position_apply hq, normalCoord_apply hq, A.rep.eval hj hm, h.unit]
  · intro u
    obtain ⟨u, rfl⟩ := (differential hχ hq).surjective u
    rw [position_apply hq, normalCoord_apply hq, h.position_deriv hχ hq hj, A.rep.eval hj hm,
      h.normal]

end Extension

/-- **Lemma 135.7** (`st:fm206-1:boundary-geometry`), geometric statement.
The witness includes the Lorentzian signature, metric representative and
diffeomorphism. Its jet formula is simultaneous for every order and all
ambient slot choices at every original point. -/
theorem boundary_geometry (h : MaximalVacuum (E := E) g j T o) (p : M) :
    ∃ A : h.Extension p, IsOpen A.region ∧ chartAt E p p ∈ A.region ∧
      MapsTo (position J j (chartAt E p) (j p)) A.region A.domain ∧
      Topology.IsEmbedding (fun x : A.region => position J j (chartAt E p) (j p) x) ∧
      ContDiffOn ℝ ∞ (position J j (chartAt E p) (j p)) A.region ∧
      (∀ x ∈ A.region, Function.Injective (fderiv ℝ (position J j (chartAt E p) (j p)) x)) ∧
      EqOn A.slice.b (coefficients (chartAt E p) h.k) A.region ∧
      ∀ z ∈ (extChartAt J (j p)).source, extChartAt J (j p) z ∈ A.domain →
        ∀ k (u : Fin (4 + k) → TangentSpace J z), h.ambient.jet k z u =
          curvatureJet A.metric k (extChartAt J (j p) z) (fun i => chartD J (j p) z (u i)) := by
  obtain ⟨A⟩ := h.local_extension p
  have hc := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  exact ⟨A, A.region_open, A.center, A.in_domain, A.embedding,
    (h.position_smooth hc (j p)).mono A.region_subset, fun _ hx => A.immersion hx,
    A.second, fun _ hz hy => h.extension_jets A.rep hz hy⟩

end Curvature.DivCurl.MaximalVacuum
