import Curvature.Optical.ClosedData.Interior

/-!
# Smooth extension of the optical frame in product charts

Definition `st:x3-098:closed-optical-data`. At an included face the
time derivative has the prescribed strict sign. Inversion is therefore
local both for the scalar normalization and for the spatial metric.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Coarea

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

local notation "S" => 𝓘(ℝ,E)

theorem dUIn_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    ExtendsAt ∞ (cylinder a c E) (coords χ p) (d.dUIn χ) :=
  (d.phase_ext χ hχ p hp hx).derivative (unique d.lt)

theorem reciprocal_ext (hχ : χ ∈ maximalAtlas S ∞ M)
    (hp : p ∈ cylinder a c M) (hx : p.2 ∈ χ.source) :
    ExtendsAt ∞ (cylinder a c E) (coords χ p) (fun z => (d.ambient.lapseIn χ z)⁻¹) :=
  (d.lapse_ext χ hχ p hp hx).inv (mem hp.1)
    (by rw [d.lapseIn_eq hx]; exact (d.positive p.1 hp.1 p.2).ne')

theorem TUIn_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    ExtendsAt ∞ (cylinder a c E) (coords χ p) (d.TUIn χ) :=
  ((d.reciprocal_ext hχ hp.1 hx).pair (d.dUIn_ext hχ hp hx)).smooth_comp
    (u := fun y : ℝ × ((ℝ × E) →L[ℝ] ℝ) => y.1 * y.2 (1,0)) (mem hp.1.1)
    (contDiff_fst.mul (contDiff_snd.clm_apply contDiff_const))

theorem bIn_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    ExtendsAt ∞ (cylinder a c E) (coords χ p) (d.bIn χ) :=
  ((d.TUIn_ext hχ hp hx).inv (mem hp.1.1) (d.TUIn_negative hχ hp hx).ne).smooth_comp
    (u := Neg.neg) (mem hp.1.1) contDiff_id.neg

theorem gradientIn_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) :
    ExtendsAt ∞ (cylinder a c E) (coords χ p) (d.gradientIn χ) := by
  letI := FiniteDimensional.complete ℝ E
  have hi : (d.ambient.spatialIn χ (coords χ p)).IsInvertible :=
    ((d.riemannian p.1 hp.1.1).toSmoothMetric.chart_metric hχ).invertible _ (χ.map_source hx)
  have he := (d.spatial_ext χ hχ p hp.1 hx).inverse (mem hp.1.1) hi
  exact (he.pair (d.dUIn_ext hχ hp hx)).smooth_comp
    (u := fun y => y.1 (y.2.comp (spaceL E))) (mem hp.1.1)
    (contDiff_fst.clm_apply (contDiff_snd.clm_comp contDiff_const))

theorem VIn_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    ExtendsAt ∞ (cylinder a c E) (coords χ p) (d.VIn χ) :=
  ((d.bIn_ext hχ hp hx).pair (d.gradientIn_ext hχ hp hx)).smooth_comp
    (u := fun y : ℝ × E => y.1 • y.2) (mem hp.1.1) (contDiff_fst.smul contDiff_snd)

theorem TIn_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ cylinder a c M)
    (hx : p.2 ∈ χ.source) : ExtendsAt ∞ (cylinder a c E) (coords χ p) (d.TIn χ) :=
  (d.reciprocal_ext hχ hp hx).smooth_comp
    (u := fun y => (y,(0 : E))) (mem hp.1) (contDiff_id.prodMk contDiff_const)

theorem LIn_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    ExtendsAt ∞ (cylinder a c E) (coords χ p) (d.LIn χ) :=
  (d.reciprocal_ext hχ hp.1 hx).pair (d.VIn_ext hχ hp hx)

theorem BIn_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    ExtendsAt ∞ (cylinder a c E) (coords χ p) (d.BIn χ) :=
  (d.reciprocal_ext hχ hp.1 hx).pair
    ((d.VIn_ext hχ hp hx).smooth_comp (u := Neg.neg) (mem hp.1.1) contDiff_id.neg)

end Curvature.Optical.ClosedData
