import Curvature.Extension.Classical.Data
import Curvature.Harmonic.Buffered.Coordinates
import Curvature.Hypersurface.SignedTraces
import Curvature.Einstein.ConstraintFields

/-!
# The scalar and trace equations in any atlas chart

Lemma 125.6 (`st:fd188-1:cap-data`). The Cartesian Christoffel
symbols are identified on the open chart target, so their ordinary
derivatives agree there as well. In the scalar contraction the two
summation indices are interchanged.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.Cap

open Harmonic (X metricMatrix smooth_metricMatrix coordinate_metric)
open Extension.Classical (Matrix3 Spatial metricTrace divergence normKsq scalarCurvature christoffel)
open Extension.Radial (partial₁)
open Atlas (coordinateBasis)

local notation "I" => 𝓘(ℝ,X)

open RicciCoordinates (Γ part)

theorem gamma_local {U : Set X} (ho : IsOpen U) {G : X → Matrix3}
    (hg : ContDiffOn ℝ ∞ G U) (l i j : Spatial) :
    EqOn (christoffel partial₁ G l i j) (Γ G l i j) U := by
  intro x hx
  have hd := (hg.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have he (a b c : Spatial) :
      partial₁ a (fun z => G z b c) x = RicciCoordinates.grad G x a b c :=
    RicciCoordinates.part_coord hd a b c
  simp only [christoffel,RicciCoordinates.Γ,RicciCoordinates.G,RicciCoordinates.L,he]

private theorem scalar_local {U : Set X} {G K : X → Matrix3}
    (h : Einstein.ConstraintFields.Patch U G K) {x : X} (hx : x ∈ U) :
    Einstein.ConstraintFields.scalar G x = scalarCurvature partial₁ G x := by
  have he := gamma_local h.openSet h.smooth_metric
  have hd (a i j : Spatial) := ((he a i j).eventuallyEq_of_mem
    (h.openSet.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
  have hc (a i j : Spatial) := he a i j hx
  rw [Einstein.ConstraintFields.scalar,Einstein.ConstraintFields.trace,
    scalarCurvature,Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  have hi : (G x)⁻¹ j l = (G x)⁻¹ l j :=
    (Matrix.isHermitian_iff_isSymm.mp (h.positive _ hx).isHermitian).inv.apply l j
  simp only [hi,RicciCoordinates.ricci,Matrix.of_apply,Finset.sum_sub_distrib,
    partial₁,Extension.Radial.basisVector,part,RicciCoordinates.axis,hd,hc]
  ring

variable (D : MaximalData) {χ : OpenPartialHomeomorph D.M X}
    (hχ : χ ∈ maximalAtlas I ∞ D.M) {p : D.M} (hp : p ∈ χ.source)

theorem symmetric (k : BilinearField I D.M) (hk : ∀ p u v, k p u v = k p v u)
    (χ : OpenPartialHomeomorph D.M X) (x : X) : (metricMatrix χ k x).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => hk _ _ _

include hχ

theorem chart_patch :
    Einstein.ConstraintFields.Patch χ.target (metricMatrix χ D.g) (metricMatrix χ D.k) :=
  ⟨χ.open_target,fun i j => RicciCoordinates.coord_regular (smooth_metricMatrix D.metric hχ) i j,
    fun i j => RicciCoordinates.coord_regular (Harmonic.Buffered.smooth_k hχ D.regular) i j,
    (coordinate_metric D.metric hχ).pos,fun x _ => symmetric D D.k D.symmetric χ x⟩

include hp

theorem second_entry (i j : Spatial) :
    metricMatrix χ D.k (χ p) i j =
      D.k p (coordinateBasis hχ hp Initial.basis i) (coordinateBasis hχ hp Initial.basis j) := by
  rw [metricMatrix,Matrix.of_apply,Atlas.coefficients_apply hχ hp,
    Atlas.coordinateBasis_apply,Atlas.coordinateBasis_apply]
  simp [Initial.basis,Sobolev.axis]

theorem inverse_gram : Initial.inverseGram D.metric (coordinateBasis hχ hp Initial.basis) =
    (metricMatrix χ D.g (χ p))⁻¹ := by
  rw [Initial.inverseGram,← Harmonic.gram_metricMatrix]
  apply congrArg Inv.inv
  ext i j
  rw [Matrix.of_apply,Chart.gram_apply,Atlas.coefficients_apply hχ hp]
  rfl

theorem chart_trace : metricTrace (metricMatrix χ D.g) (metricMatrix χ D.k) (χ p) =
    Initial.trace D.metric D.k p := by
  rw [Initial.trace_components _ _ (coordinateBasis hχ hp Initial.basis),inverse_gram D hχ hp]
  simp only [metricTrace,second_entry D hχ hp]

theorem chart_norm : normKsq (metricMatrix χ D.g) (metricMatrix χ D.k) (χ p) =
    Initial.normSq D.metric D.k p := by
  rw [Initial.normSq_components _ _ (coordinateBasis hχ hp Initial.basis),inverse_gram D hχ hp]
  simp only [normKsq,second_entry D hχ hp]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem chart_scalar : scalarCurvature partial₁ (metricMatrix χ D.g) (χ p) = D.metric.scalar p := by
  have h := chart_patch D hχ
  rw [← scalar_local h (χ.map_source hp),h.scalar_eq (χ.map_source hp),
    Harmonic.field_metricMatrix]
  exact (Hypersurface.traces_inChart D.metric.toSmoothMetric hχ hp).2.symm

end Curvature.Terminal.Cap
