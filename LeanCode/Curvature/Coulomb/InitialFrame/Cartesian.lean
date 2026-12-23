import Curvature.Coulomb.InitialFrame.Estimate

/-!
# The Euclidean metric and the initial Coulomb frame

For Corollary `st:coulomb:initial`. If `g = I`, then `E = g^{-1/2} = I` and the connection of `E`
vanishes, so the zero clause of the gauge theorem gives `φ = 0` and the frame `f₀` is Cartesian.
The corollary is assembled with one constant for all data.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.InitialFrame

open CoordinateDensity (matrix)
open Harmonic (X)
open Sobolev (axis classicalGradient)
open Canonical (AllBounded AllSobolev columns)

local notation "I" => 𝓘(ℝ, X)

variable {g : BilinearField I X} {k : Field X ℝ 2}

/-- A one-form with vanishing array vanishes. -/
theorem field_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {U : Field X V 1}
    {x : X} (h : slotArray U x = 0) : U x = 0 := by
  ext v
  have h₁ := update_axes (U x) v 0 (v 0)
  rw [update_eq_self] at h₁
  refine h₁.trans (Finset.sum_eq_zero fun p _ => ?_)
  have he : (update v 0 (axis p) : Fin 1 → X) = tupleAxis fun _ => p := by
    funext j
    rw [Fin.fin_one_eq_zero j, update_self]
    rfl
  have h₂ : U x (update v 0 (axis p)) = 0 :=
    (congrArg (fun w : Fin 1 → X => U x w) he).trans
      (congrArg (fun a : Slots 1 V => a fun _ => p) h)
  exact (congrArg (fun y : V => (show X from v 0) p • y) h₂).trans (smul_zero _)

/-- A symmetric positive definite root of the identity is the identity. -/
theorem root_one {Q : Mat₃} (hQ : Q.PosDef) (h : Q ^ 2 = 1) : Q = 1 := by
  have h₁ : IsUnit (Q + 1) := (hQ.add Matrix.PosDef.one).isUnit
  refine sub_eq_zero.mp ((h₁.mul_left_eq_zero (a := Q - 1)).mp ?_)
  have h₂ : (Q - 1) * (Q + 1) = Q ^ 2 - 1 := by noncomm_ring
  rw [h₂, h, sub_self]

/-- The rotation of the zero logarithm. -/
theorem gaugeRotation_zero (x : X) : gaugeRotation 0 x = 1 := by
  have h₁ : (0 : SkewX).representative x = 0 :=
    congrArg (fun u : ZeroAtInftyContinuousMap X Skew₃ => u x)
      (map_zero (Elliptic.X.representativeL ℝ Skew₃))
  rw [gaugeRotation, h₁]
  exact NormedSpace.exp_zero

namespace SmallDatum

variable (h : SmallDatum g k)
include h

/-- The canonical columns of the Euclidean metric. -/
theorem columns_cartesian (hI : ∀ x, matrix g x = 1) (x : X) :
    (frameArray fun j => columns g j x) = 1 := by
  obtain ⟨h₁, h₂⟩ := h.canonical.1.1 x
  exact root_one h₁ (h₂.trans (by rw [hI, inv_one]))

/-- The logarithm of the Euclidean metric vanishes. -/
theorem logarithm_cartesian (hI : ∀ x, matrix g x = 1) : logarithm g = 0 := by
  rw [← h.logarithm_eq]
  refine h.window.leafLogarithm_zero zero_mem h.connection_gauge fun w => ?_
  have h₁ (x : X) : rotational h.riemannian.toSmoothMetric (columns g) x = 0 := by
    refine field_zero ?_
    rw [Canonical.columns_connection h.riemannian h.band x]
    have h₂ : classicalGradient (matrix g) x = 0 := by
      refine PiLp.ext fun i => ?_
      change fderiv ℝ (matrix g) x (axis i) = 0
      rw [show matrix g = fun _ => 1 from funext hI, fderiv_fun_const]
      rfl
    change Canonical.connectionMap (matrix g x) (classicalGradient (matrix g) x) = 0
    rw [h₂]
    exact (Canonical.connectionMap_family.linear _).map_zero
  rw [h.window_connection]
  refine neg_eq_zero.mpr (integral_eq_zero_of_ae (.of_forall fun x => ?_))
  change Sequence.Bundle.formPair _ (rotational h.riemannian.toSmoothMetric (columns g) x) _ = 0
  rw [h₁ x]
  simp [Sequence.Bundle.formPair]

/-- The initial frame of the Euclidean metric is Cartesian. -/
theorem frame_cartesian (hI : ∀ x, matrix g x = 1) (j : Fin 3) (x : X) :
    initialFrame g j x = axis j := by
  have h₁ : (frameArray fun j => initialFrame g j x) = 1 := by
    rw [frameArray_initial, h.columns_cartesian hI, one_mul, rotation, h.logarithm_cartesian hI]
    exact gaugeRotation_zero x
  refine PiLp.ext fun i => ?_
  refine (congrFun (congrFun h₁ i) j).trans ?_
  rw [Matrix.one_apply]
  simp [axis]

end SmallDatum
end Curvature.Coulomb.InitialFrame
