import Curvature.Optical.Bootstrap.Prefix.Positive
import Curvature.Strategy.Provisional.Frame.Energies
import Curvature.Strategy.Provisional.Ordinary.Flux

/-!
# The scalar and the curvature fields of a graph face

For Lemma `st:fd152-2:sharp`. On every level of the graph branch the scalar `d` and the five null
components of the curvature are the restrictions of the fields of the prefix to the coordinate
vectors `Z_i`, and their lengths in the section metric are the screen lengths.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.Bootstrap (scalarField)
open Optical.NormalData (Event Sign)
open Tensor (oneFormEquiv scalarEquiv)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ D : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}

local notation "𝓧" => ClosedData.cylinder 0 S R₂

/-- A tensor without slots is determined by its value. -/
theorem scalar_ext {U : Tensor R₂ 0 0} {a : ℝ} (h : PlaneEnergy.form U Fin.elim0 = a) :
    (scalarEquiv R₂).symm a = U := by
  rw [LinearEquiv.symm_apply_eq,Tensor.scalarEquiv_apply U Fin.elim0 Fin.elim0,
    ← Tensor.covariant_apply]
  exact h.symm

namespace PrefixLabels

variable (L : PrefixLabels h o) (H : L.Comparison D) (σ : Sign) (θ : Sphere) (c : ℝ) {k : ℕ}
  {z : ℝ × R₂}

/-- The length of a field in the metric of the setting is the physical length on the face. -/
theorem length_setting (F : SlotField k) (hz : z ∈ 𝓧) :
    (L.setting H σ θ c).length ((L.graphChart σ θ).planeField c F) z =
      fieldLength T σ θ F ((L.graphChart σ θ).face c z) := by
  refine Eq.trans ?_ ((L.graphFace H σ θ c).norm_comp hz F)
  have he (i j) : (L.setting H σ θ c).flat z ((L.setting H σ θ c).e z.1 z.2 i)
      ((L.setting H σ θ c).e z.1 z.2 j) = if i = j then 1 else 0 :=
    ((L.setting H σ θ c).flat_apply hz _ _).trans
      ((L.setting H σ θ c).parallel.ortho z.1 hz.1 z.2 i j)
  rw [Hodge.Geometry.length,Tensor.metricNorm_ortho he,EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq,Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun w _ => congrArg (‖·‖^2) ?_)
  exact (form_components _ _ Fin.elim0 w).symm.trans (L.form_frame H σ θ c F hz w)

theorem defect_eq (hz : z ∈ 𝓧) : scalarField (L.setting H σ θ c).defect z =
    (L.graphChart σ θ).planeField c (defectField T σ θ) z :=
  scalar_ext (((L.graphChart σ θ).form_planeField c (defectField T σ θ) z Fin.elim0).trans
    (L.defects_eq H σ θ c hz).1.symm)

theorem alpha_eq (hz : z ∈ 𝓧) :
    (L.setting H σ θ c).α z = (L.graphChart σ θ).planeField c (alphaField T σ θ) z :=
  L.two_ext H σ θ c hz fun u w => (L.carries H σ θ c).alpha_value hz u w

theorem beta_eq (hz : z ∈ 𝓧) :
    (L.setting H σ θ c).β z = (L.graphChart σ θ).planeField c (betaField T σ θ) z :=
  L.one_ext H σ θ c hz fun u => (L.carries H σ θ c).beta_value hz u

theorem betaBar_eq (hz : z ∈ 𝓧) : (L.branch H σ θ).betaBar c z =
    (L.graphChart σ θ).planeField c (betaBarField T σ θ) z :=
  L.one_ext H σ θ c hz fun u =>
    ((L.branch H σ θ).betaBar_apply c z u).trans ((L.carries H σ θ c).betaBar_value hz u)

theorem rho_eq (hz : z ∈ 𝓧) : (L.setting H σ θ c).ρ z =
    rhoField T σ θ ((L.graphChart σ θ).face c z) Fin.elim0 :=
  (L.carries H σ θ c).rho_value hz

theorem sigma_eq (hz : z ∈ 𝓧) : (L.branch H σ θ).sigma c z =
    sigmaField T o σ θ ((L.graphChart σ θ).face c z) Fin.elim0 :=
  (L.carries H σ θ c).sigma_value hz

end PrefixLabels
end Curvature.Strategy.Provisional
