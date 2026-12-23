import Curvature.Optical.Buffer.AntipodalPhase
import Curvature.Optical.RayVariation.Construction
import Curvature.Strategy.Provisional.Exterior
import Curvature.Strategy.Provisional.Labels
import Curvature.TransportCap.Rays

/-!
# The increasing branches and their transported charts

Definition `st:zp-s136:signed-prefix`, the phase and the section charts. The two increasing
branches of the ordered pair are `u₋(t,x,ω)` and `-u₊(t,x,-ω)`, and both start from the glued seed.
The transported charts `(v,y)` of a branch are smooth in time, space and angle in every smooth
local frame of the planes `ω^⊥`. This is the smoothness of `(t,x,ω) ↦ Σ yᵢeᵢ(ω)` and of the inverse
as a function of `(t,v,w,ω)`, which depends on `w ∈ ℝ³` through its projection to `ω^⊥`.
-/

open Filter Set Module Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff InnerProductSpace Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere ChartPlane planeAt)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Initial.SignedChart (argument argument_plus argument_minus)
open Optical Optical.AngularGeometry
open Optical.NormalData (Sign plus minus)
open Optical.NormalizedPhase (AngularBasis SmoothAngles SmoothFrame exists_smoothFrame)
open Strategy.Provisional (CapValues Preparation planeCoordinates)
open TransportCap (Plane RayChart)

variable {S : ℝ}

/-! ### The increasing phases -/

/-- The increasing phase of a branch, `u₋(t,x,ω)` for the minus sign and `-u₊(t,x,-ω)` for the plus
sign. -/
def increasing (D : TransportedDatum S) (σ : Sign) : SpherePhase D.slab where
  isOpen := isOpen_univ
  u := fun q => -D.v σ (q.1,q.2.1) (-argument σ q.2.2)
  smooth := by
    have h1 := NormalData.param_iff_angles.mp (D.smooth σ)
    have h2 : SmoothAngles (Icc 0 S) univ
        fun q : ℝ × Space × Sphere => D.u σ (q.1,q.2.1,-argument σ q.2.2) := by
      rcases Optical.NormalData.signs σ with rfl | rfl
      · simpa only [argument_plus] using h1.antipode
      · simpa only [argument_minus,neg_neg] using h1
    have h3 := h2.map (a := fun r : ℝ => -(σ.val * r)) (contDiff_const.mul contDiff_id).neg
    exact fun χ hχ ψ hψ t ht x hx θ hθ =>
      Slab.product_iff.mp (NormalData.param_iff_angles.mpr h3) χ hχ ψ hψ t ht x hx θ hθ.1
  equation := fun p hp θ _ => (D.phase σ).equation p hp (-argument σ θ) (mem_univ _)
  positive := fun p hp θ _ => (D.phase σ).positive p hp (-argument σ θ) (mem_univ _)

variable (D : TransportedDatum S)

theorem increasing_minus (q : ℝ × Space × Sphere) : (increasing D minus).u q = D.u minus q := by
  change -(-1 * D.u minus (q.1,q.2.1,-argument minus q.2.2)) = _
  rw [argument_minus,neg_neg,neg_one_mul,neg_neg]

theorem increasing_plus (q : ℝ × Space × Sphere) :
    (increasing D plus).u q = -D.u plus (q.1,q.2.1,-q.2.2) := by
  change -(1 * D.u plus (q.1,q.2.1,-argument plus q.2.2)) = _
  rw [argument_plus,one_mul]

theorem argument_reflect (σ : Sign) (θ : Sphere) : -argument σ (-argument σ θ) = θ := by
  rcases Optical.NormalData.signs σ with rfl | rfl
  · rw [argument_plus,argument_plus,neg_neg]
  · rw [argument_minus,argument_minus,neg_neg,neg_neg]

/-- At a fixed angle a branch is a member of the family of phases `-v_σ`. -/
theorem increasing_phase (σ : Sign) (θ : Sphere) :
    (increasing D σ).phase θ = (D.phase σ).phase (-argument σ θ) := rfl

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- Both increasing branches start from the glued seed `U(x,ω)`. -/
theorem increasing_initial {P : Preparation p} {I : CutoffInput p}
    {hs : I.d.η.toReal ≤ P.threshold} (h : CapValues P I hs D) (σ : Sign) (x : Space)
    (θ : Sphere) : (increasing D σ).u (0,x,θ) = P.U I hs (x,θ) := by
  change -D.v σ (0,x) (-argument σ θ) = _
  rw [h.v,neg_neg,argument_reflect]

/-! ### Transported charts -/

section Charts

variable {J : Time.Domain} {D : NormalSlab J Space Space} {θ : Sphere}

/-- The vector `Σ yᵢeᵢ` of the plane `ω^⊥` with the coordinates `y`. -/
def planeVector (a : AngularBasis θ) (y : Plane) : Space := ∑ i, y i • (a i : Space)

theorem planeVector_eq (a : AngularBasis θ) (y : Plane) :
    planeVector a y = (a.repr.symm y : planeAt θ) := by
  rw [← a.sum_repr_symm,planeVector,Submodule.coe_sum]
  rfl

theorem planeCoordinates_vector (a : AngularBasis θ) (y : Plane) :
    planeCoordinates a (planeVector a y) = y := by
  rw [Strategy.Provisional.planeCoordinates_eq,planeVector_eq,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,LinearIsometryEquiv.apply_symm_apply]

/-- The coordinates in another basis of the plane. -/
theorem planeCoordinates_change (a b : AngularBasis θ) (y : Plane) :
    planeVector a (planeCoordinates a (planeVector b y)) = planeVector b y := by
  rw [Strategy.Provisional.planeCoordinates_eq,planeVector_eq,planeVector_eq,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,LinearIsometryEquiv.symm_apply_apply]

/-- The transported section charts `(v,y)` of an increasing phase. For each time and angle the
chart is a diffeomorphism of the slice onto `ℝ × ℝ²` with first coordinate `u_ω`, the slice metric
is between `K⁻¹I₃` and `K I₃` in the labels, and for fixed labels the inverse moves with `nL`. The
coordinates `y` refer to a basis of `ω^⊥`. The chart and the inverse are smooth in local angular
frames, stated through the vectors of `ω^⊥`. -/
structure TransportedCharts (P : SpherePhase D) (K : ℝ) where
  chart : ∀ θ, RayChart D (P.phase θ) K
  basis : ∀ θ, AngularBasis θ
  smooth : SmoothAngles J.carrier univ fun z : ℝ × Space × Sphere =>
    planeVector (basis z.2.2) ((chart z.2.2).y z.1 z.2.1)
  smooth_inverse : SmoothAngles J.carrier univ fun z : ℝ × (ℝ × Space) × Sphere =>
    (chart z.2.2).x z.1 (z.2.1.1,planeCoordinates (basis z.2.2) z.2.1.2)

end Charts

end Curvature.Aggregation
