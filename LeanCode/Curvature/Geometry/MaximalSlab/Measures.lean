import Curvature.Geometry.MaximalSlab.Norms

/-!
# Comparing volume and norms on corresponding leaves

The relabelling diffeomorphism is the identity on the ambient points.
The identities first transport the rescaled leaf to the old time label
and then use the constant spatial rescaling on that carrier. All norms
and integrals here are extended nonnegative quantities.

See `st:global-maximal:slab`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.MaximalSlab

open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Orbit)

local notation "A" => 𝓡∂ 4
local notation "R" => 𝓘(ℝ,ℝ)
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

local instance countableLevel {L : M → Prop} : SecondCountableTopology (Subtype L) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

private theorem compare {L L' : M → Prop} (e : L = L')
    [ChartedSpace X (Subtype L')] [IsManifold S ∞ (Subtype L')]
    {hg : IsLorentzian A g} (H : Level hg t L') (f : M → ℝ≥0∞) :
    letI := transferCharts e
    letI := transferManifold e
    ∀ K : Level hg t L,
      (∀ p : Subtype L, K.kLength p = H.kLength (transferDiffeo e p) ∧
        K.logLength p = H.logLength (transferDiffeo e p)) ∧
      (∀ p q : Subtype L, K.spatial.edist p q =
        H.spatial.edist (transferDiffeo e p) (transferDiffeo e q)) ∧
      (volumeMeasure K.spatial).map (transferDiffeo e) = volumeMeasure H.spatial ∧
      volumeRadius K.spatial 1 = volumeRadius H.spatial 1 ∧
      eLpNorm K.kLength 4 (volumeMeasure K.spatial) = eLpNorm H.kLength 4 (volumeMeasure H.spatial) ∧
      (∫⁻ p, f p.val ∂volumeMeasure K.spatial) = ∫⁻ q, f q.val ∂volumeMeasure H.spatial := by
  subst L
  intro K
  exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ _ => rfl, Measure.map_id,rfl,rfl,rfl⟩

variable (c : ℝ) {r : ℝ} (hr : 0 < r)

theorem volume_scale (s : J) :
    volumeMeasure (h.level_scale c hr s).spatial = ENNReal.ofReal ((r^3)⁻¹) • h.volume s :=
  Scaling.slice_volume (h.spacelike s) hr (EuclideanSpace.basisFun (Fin 3) ℝ)

theorem pointwise_scale (u : h.times c hr) (p : Leaf (h.times c hr) (scaleClock t c r) u) :
    letI := h.scaleCharts c hr
    letI := h.scaleManifold c hr
    let s := (h.index c hr).symm u
    let q := h.relabel c hr u p
    let K := (h.rescale c hr).level u
    K.kLength p = r * (h.level s).kLength q ∧
      K.logLength p = r * (h.level s).logLength q := by
  letI := h.scaleCharts c hr
  letI := h.scaleManifold c hr
  intro s q K
  obtain ⟨hk,hl⟩ := (compare (h.predicate c hr u) (h.level_scale c hr s) 0 K).1 p
  exact ⟨hk.trans (h.second_length c hr s q),hl.trans (h.log_length c hr s q)⟩

theorem distance_scale (u : h.times c hr) (p q : Leaf (h.times c hr) (scaleClock t c r) u) :
    letI := h.scaleCharts c hr
    letI := h.scaleManifold c hr
    let s := (h.index c hr).symm u
    ((h.rescale c hr).level u).spatial.edist p q =
      ENNReal.ofReal r⁻¹ * (h.level s).spatial.edist (h.relabel c hr u p) (h.relabel c hr u q) := by
  letI := h.scaleCharts c hr
  letI := h.scaleManifold c hr
  intro s
  have he := (compare (h.predicate c hr u) (h.level_scale c hr s) 0
    ((h.rescale c hr).level u)).2.1 p q
  exact he.trans (SpatialScaling.edist_scale (h.level s).spatial hr
    (h.level_scale c hr s).spatial _ _)

theorem measure_scale (u : h.times c hr) :
    letI := h.scaleCharts c hr
    letI := h.scaleManifold c hr
    ((h.rescale c hr).volume u).map (h.relabel c hr u) =
      ENNReal.ofReal ((r^3)⁻¹) • h.volume ((h.index c hr).symm u) := by
  letI := h.scaleCharts c hr
  letI := h.scaleManifold c hr
  let s := (h.index c hr).symm u
  have he := (compare (h.predicate c hr u) (h.level_scale c hr s) 0
    ((h.rescale c hr).level u)).2.2.1
  exact he.trans (h.volume_scale c hr s)

theorem v_scale (u : h.times c hr) :
    letI := h.scaleCharts c hr
    letI := h.scaleManifold c hr
    (h.rescale c hr).v u = volumeRadius (h.level ((h.index c hr).symm u)).spatial r := by
  letI := h.scaleCharts c hr
  letI := h.scaleManifold c hr
  let s := (h.index c hr).symm u
  have he := (compare (h.predicate c hr u) (h.level_scale c hr s) 0
    ((h.rescale c hr).level u)).2.2.2.1
  refine he.trans ?_
  simpa only [mul_one] using! radius_scale (h.level s).spatial hr (h.level_scale c hr s).spatial 1

def kL4 (s : J) := eLpNorm (h.level s).kLength 4 (h.volume s)

def curvatureIntegral (s : J) :=
  ∫⁻ p : Leaf J t s, ENNReal.ofReal (h.curvatureLength p.val ^ 2) ∂h.volume s

theorem kL4_eq (s : J) : h.kL4 s = h.spatialSize s (Tensor.ofFormField (h.spacelike s).k) 4 := rfl

theorem kL4_scale (u : h.times c hr) :
    letI := h.scaleCharts c hr
    letI := h.scaleManifold c hr
    (h.rescale c hr).kL4 u = ENNReal.ofReal (r ^ (1/4:ℝ)) * h.kL4 ((h.index c hr).symm u) := by
  letI := h.scaleCharts c hr
  letI := h.scaleManifold c hr
  let s := (h.index c hr).symm u
  have he := (compare (h.predicate c hr u) (h.level_scale c hr s) 0
    ((h.rescale c hr).level u)).2.2.2.2.1
  exact he.trans (fourth_scaling hr (h.volume_scale c hr s) (h.second_length c hr s))

theorem curvature_integral_scale (u : h.times c hr) :
    letI := h.scaleCharts c hr
    letI := h.scaleManifold c hr
    (h.rescale c hr).curvatureIntegral u =
      ENNReal.ofReal r * h.curvatureIntegral ((h.index c hr).symm u) := by
  letI := h.scaleCharts c hr
  letI := h.scaleManifold c hr
  let s := (h.index c hr).symm u
  let K := h.rescale c hr
  have he := (compare (h.predicate c hr u) (h.level_scale c hr s)
    (fun p => ENNReal.ofReal (K.curvatureLength p ^ 2)) (K.level u)).2.2.2.2.2
  exact he.trans (square_scaling hr (h.volume_scale c hr s) (f := fun q => h.curvatureLength q.val)
    (f' := fun q => K.curvatureLength q.val) (fun q => h.curvature_length c hr q.val))

end Curvature.MaximalSlab
