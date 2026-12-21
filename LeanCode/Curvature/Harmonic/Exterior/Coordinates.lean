import Curvature.Harmonic.Exterior.Coordinates.Transfer

/-!
# Harmonic coordinates on one weighted end

Proposition 133.8 (`st:a3-harmonic-end:coordinates`). The new chart
is the composition with the global anchored correction, restricted
to the preimage of a full exterior. Its compact complement contains
the original core. The two weighted memberships are on the entire
new chart. The argument works for any smooth covariant two-tensor.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorCoordinates

open Weighted (MemWeighted exterior)
open Weighted.TensorChange (Comparable)
open MetricChange (jac)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [ConnectedSpace M] {g k : BilinearField I M}

theorem Correction.sup_bound {G : X → RicciCoordinates.Mat 3} {L : ℝ} {v : X → X}
    (h : Correction G L v) : (⨆ x, ‖jac v x‖) ≤ 1/4 :=
  ciSup_le h.small

/-- The compact set removed is the complement of the source of `y`.
The field `y.harmonic` gives the intrinsic equation, equivalently
`hessian_zero`. The pointwise filled equation is `Correction.equation`
and its weak version is `Correction.weak_equation`. -/
theorem coordinates (c : EndChart M) (hg : IsRiemannian I g) (hc : hg.LengthComplete)
    (hk : Atlas.SmoothEntries Initial.basis k)
    (hm : MemWeighted (exterior 1) 2 (-1/2) (c.metricArray g))
    (hn : MemWeighted (exterior 1) 1 (-3/2) (c.array k)) :
    ∃ (L r : ℝ) (v : X → X) (y : ExteriorChart hg r (25/8)),
      4 ≤ L ∧ 1 < r ∧ r = 3*L ∧ IsCompact y.y.sourceᶜ ∧ c.core ⊆ y.y.sourceᶜ ∧
      MapsTo c.chart y.y.source (exterior (2*L)) ∧ EqOn y.y ((id+v) ∘ c.chart) y.y.source ∧
      Correction (metricMatrix c.chart g) L v ∧
      (∀ x ∈ exterior r, Comparable (y.G x) (8/25) (8/3)) ∧
      MemWeighted (exterior r) 2 (-1/2) (y.G-1) ∧
      MemWeighted (exterior r) 1 (-3/2) (y.J k) := by
  have hs : ContDiffOn ℝ ∞ (metricMatrix c.chart g) (exterior 1) := by
    rw [← c.target]
    exact smooth_metricMatrix hg c.atlas
  have hp (x) (hx : x ∈ exterior 1) :=
    (coordinate_metric hg c.atlas).pos x (c.target.ge hx)
  obtain ⟨L,v,hv⟩ := correction_exists hs hp (metric_mem c g hm)
  obtain ⟨χ,h⟩ := change_exists hv.large hv.smooth hv.origin hv.small
  obtain ⟨he,hg',hk'⟩ := h.transfer c hv hk hn
  have hr : 1 < 3*L := by linarith [hv.large]
  let y : ExteriorChart hg (3*L) (25/8) :=
    ⟨c.chart.trans χ,zero_lt_one.trans hr,by norm_num,h.chart_atlas c,h.chart_target c,
      h.harmonic c hv hg,comparison (h.chart_target c) he⟩
  refine ⟨L,3*L,v,y,hv.large,hr,rfl,h.compact c hg hc hm,?_,?_,?_,hv,he,hg',hk'⟩
  · exact fun p hp hy => (c.source.le hy.1) hp
  · exact fun _ hp => h.outside hp.2
  · exact fun _ hp => (h.agree hp.2).symm

end Curvature.Harmonic.ExteriorCoordinates
