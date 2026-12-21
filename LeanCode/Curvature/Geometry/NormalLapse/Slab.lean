import Curvature.Geometry.NormalLapse.Differential
import Curvature.Measure.Coarea.Temporal.Basic

/-!
# The time faces of the normal product

For `st:a30-smooth-trace:normal-lapse`, the submersion property of the
clock and the invertibility of the product chart identify the interior.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalLapse
open NormalFoliation (space time)
open Atlas (differential)

variable {E V H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace V N]

local notation "S" => 𝓘(ℝ,V)

variable [FiniteDimensional ℝ E]

variable {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {X : ℝ × N → M} {χ : OpenPartialHomeomorph N V} {a : M}
    {s : ℝ} {x : N}

variable [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,V) ∞ N]
    (P : Product (V := V) I g J t X)

namespace Product

include P

omit [IsManifold 𝓘(ℝ,V) ∞ N] [IsManifold I ∞ M] in
theorem clock_smooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ t := by
  intro p
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨τ,D,hτ⟩ := P.clock p p hp
  have h := (hτ.smooth.contDiffAt (hτ.isOpen.mem_nhds hτ.mem)).contMDiffAt
  apply (h.comp p contMDiffAt_extChartAt).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds' hp,
    (continuousAt_extChartAt' hp).preimage_mem_nhds (hτ.isOpen.mem_nhds hτ.mem)] with z hz hD
  exact (hτ.agrees _ hz hD).symm

/- At interior points the nonzero differential of the clock gives an
open interval of clock values. -/
omit [IsManifold 𝓘(ℝ,V) ∞ N] in
theorem clock_interior {p : M} (hp : I.IsInteriorPoint p) : t p ∈ interior J.carrier := by
  letI := FiniteDimensional.complete ℝ E
  have hs := mem_extChartAt_source (I := I) p
  obtain ⟨τ,D,hτ⟩ := P.clock p p hs
  have hd := (hτ.smooth.contDiffAt (hτ.isOpen.mem_nhds hτ.mem)).hasStrictFDerivAt (by simp)
  have he := P.metric.toSmoothMetric.normalVelocity_clock (P.timelike p)
  rw [hτ.deriv hs hτ.mem,ContinuousLinearMap.comp_apply] at he
  have hm := hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr (by
    intro r
    refine ⟨r • chartD I p p (normalVelocity I g t p),?_⟩
    change fderiv ℝ τ _ _ = _
    rw [map_smul,he,smul_eq_mul,mul_one]))
  rw [hτ.agrees p hs hτ.mem] at hm
  rw [mem_interior_iff_mem_nhds,← hm,Filter.mem_map]
  filter_upwards [mem_interior_iff_mem_nhds.mp (ModelWithCorners.isInteriorPoint_iff.mp hp),
    hτ.isOpen.mem_nhds hτ.mem] with y hy hD
  obtain ⟨q,hq,rfl⟩ := (extChartAt I p).surjOn hy
  rw [mem_preimage,hτ.agrees q hq hD]
  exact P.values q

variable [FiniteDimensional ℝ V]

/- At interior times the local diffeomorphism gives an open subset in
the extended ambient chart, which excludes a boundary point. -/
omit [IsManifold I ∞ M] in
theorem point_interior (hs : s ∈ interior J.carrier) (x : N) : I.IsInteriorPoint (X (s,x)) := by
  letI := FiniteDimensional.complete ℝ E
  letI := FiniteDimensional.complete ℝ V
  let χ := chartAt V x
  let p := X (s,x)
  have hx : x ∈ χ.source := mem_chart_source _ _
  have hc := chart_mem_maximalAtlas (I := S) (n := ∞) x
  obtain ⟨R,hr⟩ := P.chart χ hc s (interior_subset hs) x hx p (mem_extChartAt_source _)
  have hd := (R.smooth.contDiffAt (R.isOpen.mem_nhds hr)).hasStrictFDerivAt (by simp)
  have hi := R.invertible (s,χ x) ⟨⟨interior_subset hs,χ.map_source hx⟩,hr⟩
  have hm := hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hi.surjective)
  rw [R.agrees _ (interior_subset hs) _ hx hr] at hm
  rw [ModelWithCorners.isInteriorPoint_iff,mem_interior_iff_mem_nhds,← hm,Filter.mem_map]
  filter_upwards [(isOpen_interior.prod χ.open_target).mem_nhds
    (show (s,χ x) ∈ interior J.carrier ×ˢ χ.target from ⟨hs,χ.map_source hx⟩),
    R.isOpen.mem_nhds hr] with y hy hD
  obtain ⟨u,v⟩ := y
  obtain ⟨q,hq,hv⟩ := χ.surjOn hy.2
  change χ q = v at hv
  subst v
  rw [mem_preimage,R.agrees _ (interior_subset hy.1) q hq hD]
  exact (extChartAt I p).map_source (R.maps _ (interior_subset hy.1) _ hq hD)

theorem interior_iff (p : M) : I.IsInteriorPoint p ↔ t p ∈ interior J.carrier := by
  refine ⟨P.clock_interior,?_⟩
  obtain ⟨⟨s,x⟩,rfl⟩ := P.onto p
  rw [P.level s s.property x]
  exact fun hs => P.point_interior hs x

theorem slab : Coarea.TemporalSlab (V := V) I g J t (fun _ => N) (fun s => leaf X s) :=
  ⟨P.dimension,P.spatial,P.metric,P.clock_smooth.of_le (by simp),P.timelike,P.values,P.interior_iff,
    P.levels,fun r => P.leaf_embedding r.property,fun r => P.leaf_smooth r.property,
    fun r => P.leaf_injective r.property⟩

end Product
end Curvature.NormalLapse
