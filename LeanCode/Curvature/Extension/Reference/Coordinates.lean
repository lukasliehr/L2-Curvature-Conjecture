import Curvature.Extension.SelectedData
import Curvature.Einstein.ConstraintFields
import Curvature.Geometry.Temporal.Interior.Model
import Curvature.Introduction.Maximal
import Curvature.Hypersurface.SignedTraces

/-!
# Cartesian contractions of the joined fields

Part 19, `st:reference-Rendall:setting`. Use the identity chart
of the given carrier. The Christoffel symbols in the extension
and in the curvature computation agree as functions, hence also
under differentiation in the scalar contraction.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped Matrix.Norms.Frobenius ContDiff Manifold Topology
noncomputable section

namespace Curvature.Extension.Classical.Cartesian


open Atlas


local notation "I" => 𝓘(ℝ, X)
local notation "χ" => OpenPartialHomeomorph.refl X

variable {g k : X → Sym} {x : X}

theorem chart : χ ∈ maximalAtlas I ∞ X := chart_mem_maximalAtlas (0 : X)

theorem entries (hs : ContDiff ℝ ∞ k) :
    Atlas.SmoothEntries Initial.basis (Final.metricField k) := by
  rw [Atlas.smoothEntries_iff_preferred]
  exact (Atlas.smoothEntries_iff_preferred _).mp (Final.metricField_entries hs)

theorem coefficients_eq (k : X → Sym) :
    coefficients χ (Final.metricField k) = RicciCoordinates.field (matrixField k) :=
  Temporal.Interior.coefficients_refl (RicciCoordinates.field (matrixField k))

theorem patch (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (hp : Elliptic g) :
    Einstein.ConstraintFields.Patch univ (matrixField g) (matrixField k) :=
  ⟨isOpen_univ, fun i j => ((entry i j).contDiff.comp hg).contDiffOn,
    fun i j => ((entry i j).contDiff.comp hk).contDiffOn, hp.positive,
    fun x _ => (mem_Sym _).mp (k x).property⟩

abbrev basis (x : X) := coordinateBasis chart (show x ∈ (χ).source from trivial) Initial.basis

theorem form_entry (k : X → Sym) (x : X) (i j : Spatial) :
    Final.metricField k x (basis x i) (basis x j) = matrixField k x i j := by
  have he := coefficients_apply (g := Final.metricField k) chart (show x ∈ (χ).source from trivial)
    (Initial.basis i) (Initial.basis j)
  rw [coefficients_eq] at he
  refine he.symm.trans ?_
  rw [show Initial.basis i = _ from RicciCoordinates.basis_apply i,
    show Initial.basis j = _ from RicciCoordinates.basis_apply j]
  exact RicciCoordinates.form_axis _ _ _

theorem inverse (hg : IsRiemannian I (Final.metricField g)) (x : X) :
    Initial.inverseGram hg (basis x) = (matrixField g x)⁻¹ := by
  unfold Initial.inverseGram
  apply congrArg Inv.inv
  ext i j
  exact form_entry _ _ _ _

theorem trace (hg : IsRiemannian I (Final.metricField g)) (k : X → Sym) (x : X) :
    Initial.trace hg (Final.metricField k) x = metricTrace (matrixField g) (matrixField k) x := by
  rw [Initial.trace_components _ _ (basis x),inverse]
  simp only [form_entry,metricTrace]

theorem norm_sq (hg : IsRiemannian I (Final.metricField g)) (k : X → Sym) (x : X) :
    Initial.normSq hg (Final.metricField k) x = normKsq (matrixField g) (matrixField k) x := by
  rw [Initial.normSq_components _ _ (basis x),inverse]
  simp only [form_entry,normKsq]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem gamma {h : X → Matrix3} (hs : ContDiff ℝ ∞ h) (a i j : Spatial) :
    christoffel Radial.partial₁ h a i j = RicciCoordinates.Γ h a i j := by
  funext y
  have he (r s t : Spatial) : Radial.partial₁ r (fun z => h z s t) y =
      RicciCoordinates.grad h y r s t :=
    RicciCoordinates.part_coord (hs.differentiable (by simp) y) _ _ _
  simp only [christoffel, RicciCoordinates.Γ, RicciCoordinates.G, RicciCoordinates.L, he]

theorem scalar (hg : IsRiemannian I (Final.metricField g))
    (h : Einstein.ConstraintFields.Patch univ (matrixField g) (matrixField k)) (x : X) :
    hg.scalar x = scalarCurvature Radial.partial₁ (matrixField g) x := by
  rw [(Hypersurface.traces_inChart hg.toSmoothMetric chart (show x ∈ (χ).source from trivial)).2,
    coefficients_eq, ← h.scalar_eq (mem_univ _)]
  have hs := contDiffOn_univ.mp h.smooth_metric
  rw [Einstein.ConstraintFields.scalar,Einstein.ConstraintFields.trace,scalarCurvature,Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  have hi : (matrixField g x)⁻¹ j l = (matrixField g x)⁻¹ l j :=
    (Matrix.isHermitian_iff_isSymm.mp (h.positive _ (mem_univ x)).isHermitian).inv.apply l j
  simp only [show (χ) x = x from rfl, hi, RicciCoordinates.ricci, Matrix.of_apply, gamma hs, Finset.sum_sub_distrib,
    Radial.partial₁, Radial.basisVector, RicciCoordinates.part, RicciCoordinates.axis]
  ring

end Curvature.Extension.Classical.Cartesian
