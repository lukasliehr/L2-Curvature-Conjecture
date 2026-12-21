import Curvature.Initial.Local.Derivatives
import Curvature.Initial.Annulus.Input
import Curvature.Geometry.Riemannian

/-!
# Ambient geometry for the initial graph

Definition 44.1 (`st:initial-local:notation`). Use the Cartesian field
as the actual bilinear form on the model manifold, and the directional
derivative along the graph to identify its geometric normal derivative.
-/

open Filter Set Manifold IsManifold
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Manifold
noncomputable section

namespace Curvature.Initial.Local

open Parabolic.Graph
open RicciCoordinates (form field)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ,Ambient)

abbrev ambient (g : Field) := Temporal.Interior.field (field g)

structure SmoothData (g k : Field) : Prop where
  metric : ContDiff ℝ ∞ g
  tensor : ContDiff ℝ ∞ k
  positive : ∀ x, (g x).PosDef
  symm : ∀ x, (k x).IsSymm

variable {g k : Field} {R : ℝ}

theorem of_radius (h : Data R g k) : SmoothData g k :=
  ⟨h.metric,h.tensor,h.positive,h.symm⟩

theorem of_arrays {u v : Ambient → Extension.Classical.Sym}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ x, (Extension.Classical.matrixField u x).PosDef) :
    SmoothData (Extension.Classical.matrixField u) (Extension.Classical.matrixField v) :=
  ⟨Extension.Classical.Interior.matrix_smooth hu,Extension.Classical.Interior.matrix_smooth hv,
    hp,fun x => (Extension.Classical.mem_Sym _).mp (v x).property⟩

theorem entries (hg : ContDiff ℝ ∞ g) :
    Atlas.SmoothEntries (RicciCoordinates.basis 3) (ambient g) := by
  rw [Atlas.smoothEntries_iff_preferred]
  intro x
  change ContDiffAt ℝ ∞ (Atlas.coefficients (OpenPartialHomeomorph.refl Ambient) (ambient g)) x
  rw [Temporal.Interior.coefficients_refl]
  exact (contDiffOn_univ.mp (RicciCoordinates.field_regular hg.contDiffOn)).contDiffAt

theorem transition (g : Field) {χ : OpenPartialHomeomorph Ambient Ambient}
    (hχ : χ ∈ maximalAtlas I ∞ Ambient) {x : Ambient} (hx : x ∈ χ.source) (v w : Ambient) :
    Atlas.coefficients χ (ambient g) (χ x) v w =
      form (g x) (fderiv ℝ χ.symm (χ x) v) (fderiv ℝ χ.symm (χ x) w) := by
  have he := Atlas.coefficients_transition hχ hx Extension.Classical.Cartesian.chart
    (show x ∈ (OpenPartialHomeomorph.refl Ambient).source from trivial) (ambient g) v w
  rw [Temporal.Interior.coefficients_refl] at he
  exact he

namespace SmoothData
variable (h : SmoothData g k)
include h

theorem patch : Einstein.ConstraintFields.Patch univ g k :=
  ⟨isOpen_univ,fun i j => RicciCoordinates.coord_regular h.metric.contDiffOn i j,
    fun i j => RicciCoordinates.coord_regular h.tensor.contDiffOn i j,
    fun x _ => h.positive x,fun x _ => h.symm x⟩

theorem riemannian : IsRiemannian I (ambient g) :=
  ⟨Temporal.Interior.smooth h.patch.chart,fun x _ hv => form_positive (h.positive x) hv⟩

theorem metric_bundle :
    ∃ G : Bundle.ContMDiffRiemannianMetric I ∞ Ambient (TangentSpace I (M := Ambient)),
      G.inner = ambient g :=
  (Atlas.smoothEntries_iff_riemannianMetric (RicciCoordinates.basis 3)
    (g := ambient g) (fun x => RicciCoordinates.form_symm (Matrix.isHermitian_iff_isSymm.mp
      (h.positive x).isHermitian)) (fun x _ hv => form_positive (h.positive x) hv)).mp (entries h.metric)

theorem positive_chart {χ : OpenPartialHomeomorph Ambient Ambient}
    (hχ : χ ∈ maximalAtlas I ∞ Ambient) {x : Ambient} (hx : x ∈ χ.source)
    {v : Ambient} (hv : v ≠ 0) : 0 < Atlas.coefficients χ (ambient g) (χ x) v v := by
  rw [Atlas.coefficients_apply hχ hx]
  exact form_positive (h.positive x) (fun he =>
    hv ((Atlas.differential hχ hx).symm.injective (he.trans (map_zero _).symm)))

theorem det (x : Ambient) :
    0 < (g x).det ∧ g x * (g x)⁻¹ = 1 ∧ (g x)⁻¹ * g x = 1 :=
  ⟨(h.positive x).det_pos,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.positive x).det_pos.ne'),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.positive x).det_pos.ne')⟩

variable {J : Set ℝ} {f : Label → ℝ} {w : Label}

theorem along (hs : SpatialRegular J f) (hw : w ∈ strip J) (i : Fin 2)
    (V : Label → Ambient) :
    AlongMap.D h.riemannian.toSmoothMetric (0,axis i) (Temporal.Interior.vector (Φ f) V) w =
      nabla g f i V w := by
  rw [Temporal.Interior.D_model h.patch.chart,AlongMap.coordinateD,
    Parameter.part_space,Parameter.part_space]
  change spatial i V w + Chart.christoffel (field g) (Φ f w) (spatial i (Φ f) w) (V w) = _
  rw [hs.spatial_Φ hw.1,nabla,connection_eq_christoffel h.patch.metric₂ h.metric.contDiffOn
    (mem_univ _)]

theorem second_form (hs : SpatialRegular J f) (hw : w ∈ strip J) (i j : Fin 2) :
    ambient g (Φ f w)
      (AlongMap.D h.riemannian.toSmoothMetric (0,axis i)
        (Temporal.Interior.vector (Φ f) (Parabolic.Graph.normal g f)) w) (X (slope f w) j) =
      theta g f w i j := by
  rw [h.along hs hw]
  rfl

end SmoothData
end Curvature.Initial.Local
