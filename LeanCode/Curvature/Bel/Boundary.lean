import Curvature.Bel.Boundary.Pointwise
import Curvature.Bel.Boundary.LeafVolume
import Curvature.Bel.Boundary.Scale

/-!
# Boundary densities and the null boundary measure

Lemma 19.23 (`st:bel:boundary`). The transverse insertion in an
oriented ambient chart has the signs of `Surface.signed_spacelike`
and `Surface.signed`. The latter formula applies to the measure
obtained from any normalized transverse field. Its positive rescaling
law is `Surface.measure_scaled`. At an interior point `null_chart`
uses a single product chart for every nonnegative integrand.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Bel.Boundary

local notation "P" => 𝓘(ℝ,Plane)
variable {F H K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {j : M → N} {g : BilinearField J N}
    [FiniteDimensional ℝ F] [IsManifold J 1 N] {W T V X : Along J j}
    {t n : M → ℝ} {p : M}

/-- For a spacelike hypersurface the tangent hyperplane condition
follows from orthogonality and the unit timelike condition. -/
theorem Surface.of_normal [IsManifold I 1 M] (hd : finrank ℝ F = 4) (hg : IsLorentzian J g)
    (hj : ContMDiff I J ∞ j) (hi : ∀ p, Function.Injective (mfderiv I J j p))
    (hw : ContinuousAlong J j W) (hu : ∀ p, g (j p) (W p) (W p) = -1)
    (ho : ∀ p v, g (j p) (W p) (mfderiv I J j p v) = 0) : Surface I J g j W := by
  exact ⟨hd,hg,hj,hi,fun p => normal_hyperplane hd hg (hi p) (hu p) (ho p),hw⟩

theorem Surface.transversal (h : Surface I J g j W)
    (hX : ContinuousAlong J j X)
    (ht : ∀ p, X p ∉ LinearMap.range (mfderiv I J j p).toLinearMap) :
    Normalized g W (transverse g W X) := by
  refine h.normalized hX (fun p hh => ht p ?_)
  rw [h.tangent,LinearMap.mem_ker]
  exact hh

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The measure attached to the supplied normal has the same chart
integrals for every normalized transversal. This also characterizes
it uniquely among Borel measures. -/
theorem null_measure [IsManifold I 1 M] (h : Surface I J g j W)
    (hX : ContinuousAlong J j X)
    (ht : ∀ p, X p ∉ LinearMap.range (mfderiv I J j p).toLinearMap) :
    ∃! μ : Measure M, IsLocallyFiniteMeasure μ ∧
      (∀ K, IsCompact K → μ K < ⊤) ∧ SigmaFinite μ ∧
      ∀ V, Normalized g W V → ∀ C : MetricCoordinates I M, ∀ f : M → ℝ≥0∞, Measurable f →
        (∫⁻ p in C.target, f p ∂μ) =
          ∫⁻ y in C.source, f (C.toFun y) * ENNReal.ofReal (h.density C V y) := by
  have hv := h.transversal hX ht
  obtain ⟨hl,hk,hs⟩ := h.properties hv
  refine ⟨h.measure hv,⟨hl,hk,hs,?_⟩,fun μ hμ => h.eq_measure_of_lintegral hv
    (hμ.2.2.2 _ hv)⟩
  intro V hV C f hf
  rw [← h.independent_measure hv hV]
  exact h.lintegral_patch hV C hf

omit [ChartedSpace H M] in
theorem half_space_null [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    (h : Surface (𝓡∂ 3) J g j W) (hv : Normalized g W V) :
    h.measure hv ((𝓡∂ 3).boundary M) = 0 :=
  h.boundary_null hv (halfSpace_boundary_null 3)

section Product

variable [IsManifold I ∞ M] [IsManifold J ∞ N]

/-- Product disintegration on the hypersurface. Each spatial domain
is an embedded copy of the open parameter set, equipped with the
pullback of the ambient metric. The formula is an extended integral
identity, without finiteness assumptions on the integrand. -/
theorem null_chart (h : Surface I J g j W) (hv : Normalized g W V)
    (σ : Slicing I g W T t n) (hp : I.IsInteriorPoint p) :
    ∃ C : Adapted I p t,
      (∀ z ∈ C.domain, t (C.e.symm z) = z.1) ∧
      (∀ r, ∀ hr : r ∈ Ioo C.a C.b, Topology.IsEmbedding (C.slice r) ∧
        ContMDiff P I ∞ (C.slice r) ∧
        sliceArea C.e.symm C.Y (area g j C) r =
          ((σ.leaf_metric h C hr).toSmoothMetric.volumeMeasure planeBasis).map (C.slice r)) ∧
      ∀ f : M → ℝ≥0∞, Measurable f →
        let F (q : M) := f q * ENNReal.ofReal (n q)
        let G (u : ℝ) := ∫⁻ q, F q ∂sliceArea C.e.symm C.Y (area g j C) u
        (∫⁻ q in C.e.source, f q ∂(h.measure hv)) =
          (∫⁻ u in Ioo C.a C.b, ∫⁻ y in C.Y, F (C.e.symm (u,y)) * ENNReal.ofReal (area g j C (u,y))) ∧
        (∫⁻ q in C.e.source, f q ∂(h.measure hv)) = (∫⁻ u in Ioo C.a C.b, G u) ∧
        Measurable ((Ioo C.a C.b).restrict G) := by
  obtain ⟨C⟩ := σ.chart h hp
  exact ⟨C,fun _ hz => C.level hz.1 hz.2,
    fun _ hr => ⟨C.slice_embedding hr,C.slice_smooth hr,σ.slice_measure h C hr hv⟩,
    fun _ hf => σ.disintegrate h C hv hf⟩

end Product
end Curvature.Bel.Boundary
