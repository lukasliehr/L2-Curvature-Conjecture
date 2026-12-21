import Curvature.Einstein.EndWaves.Constraints.Chart
import Curvature.Harmonic.Buffered.Coordinates

/-!
# Maximal data in an arbitrary wave-atlas chart

For `st:fd203-3:cut` take the original signed second form. Unlike
the reversed end construction, these initial data use the given
time orientation. All component contractions are intrinsic.
-/

open Filter Module Set Manifold IsManifold
open scoped Matrix.Norms.Frobenius ContDiff Manifold Topology
noncomputable section

namespace Curvature.WaveAtlas
open Atlas
open Weighted (X)
open Harmonic (metricMatrix)
open Einstein.ConstraintFields
open Einstein.EndWaves.Constraints (gamma_local ricci_local)
open RicciCoordinates (Γ part)

local notation "I" => 𝓘(ℝ,X)
variable (D : MaximalData) {c : OpenPartialHomeomorph D.M X}
    (hc : c ∈ maximalAtlas I ∞ D.M) {p : D.M} {x : X}

include hc

namespace Constraints

theorem second_entry (hp : p ∈ c.source) (i j : Fin 3) :
    metricMatrix c D.k (c p) i j =
      D.k p (coordinateBasis hc hp Initial.basis i)
        (coordinateBasis hc hp Initial.basis j) := by
  rw [metricMatrix,Matrix.of_apply,coefficients_apply hc hp,
    coordinateBasis_apply,coordinateBasis_apply]
  simp [Initial.basis,Sobolev.axis]

theorem inverse_gram (hp : p ∈ c.source) :
    Initial.inverseGram D.metric (coordinateBasis hc hp Initial.basis) =
      (metricMatrix c D.g (c p))⁻¹ := by
  rw [Initial.inverseGram,← Harmonic.gram_metricMatrix]
  apply congrArg Inv.inv
  ext i j
  rw [Matrix.of_apply,Chart.gram_apply,coefficients_apply hc hp]
  rfl

theorem trace_zero (hp : p ∈ c.source) :
    trace (metricMatrix c D.g) (metricMatrix c D.k) (c p) = 0 := by
  have ht := D.maximal p
  rw [Initial.trace_components D.metric D.k (coordinateBasis hc hp Initial.basis),
    inverse_gram D hc hp] at ht
  simp only [trace,second_entry D hc hp,ht]

theorem normSq_eq (hp : p ∈ c.source) :
    normSq (metricMatrix c D.g) (metricMatrix c D.k) (c p) = Initial.normSq D.metric D.k p := by
  rw [Initial.normSq_components D.metric D.k (coordinateBasis hc hp Initial.basis),
    inverse_gram D hc hp]
  simp only [normSq,second_entry D hc hp]

theorem scalar_eq (hp : p ∈ c.source) :
    scalar (metricMatrix c D.g) (c p) = D.metric.scalar p := by
  rw [(Hypersurface.traces_inChart D.metric.toSmoothMetric hc hp).2,
    (D.metric.chart_metric hc).scalar_eq_sum (c.map_source hp) Initial.basis]
  simp only [scalar,trace,Initial.basis,Harmonic.gram_metricMatrix,
    Harmonic.metricMatrix_ricci D.metric hc (c.map_source hp)]
  simp [Sobolev.axis]

end Constraints

theorem second_symmetric (hx : x ∈ c.target) : (metricMatrix c D.k x).IsSymm := by
  obtain ⟨p,hp,rfl⟩ := c.surjOn hx
  refine Matrix.IsSymm.ext fun i j => ?_
  rw [Constraints.second_entry D hc hp,Constraints.second_entry D hc hp,D.symmetric]

end Curvature.WaveAtlas
