import Curvature.Initial.StripTensor.Basic
import Curvature.Initial.Continuity.Rotation.Connection
import Curvature.Tensor.Commutation.Infinitesimal

/-!
# Rotation of connection matrices in every tensor type

The derivative direction transforms along with the moving slot.
The resulting matrix relation passes to the two tensor powers,
including the type with no slots.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.StripTensor
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region)
open Local (rotate)
open ForcedStrip (Phase Regular AmbientTensor entries)
open RicciCoordinates (Mat form field)
open FirstOrder.Tensor (TField Smooth entry gamma ordinary)
open Curvature.Tensor (Entries covar)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open Tensor (powerMatrix infinitesimal infinitesimal_intertwine)

theorem frame_eq (g : Field) (x v : Ambient) :
    Tensor.frameMatrix (RicciCoordinates.basis 3) (Chart.christoffel (field g) x v) =
      gamma g x v := by
  ext i j
  rw [Tensor.frameMatrix_apply,Module.Basis.dualBasis_apply,RicciCoordinates.basis_repr,
    RicciCoordinates.basis_apply]
  rfl

theorem gamma_intertwine {g : Field} {Q : Mat 3} (hQ : Qᵀ * Q = 1)
    (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef) (x v : Ambient) :
    Q * gamma (rotate Q g) x v =
      gamma g (euclideanOperator Q x) (euclideanOperator Q v) * Q := by
  ext i j
  have he : euclideanOperator Q (axis j) = ∑ k, Q k j • axis k := by
    conv_lhs => rw [← Sobolev.sum_coord_axis (euclideanOperator Q (axis j))]
    exact Finset.sum_congr rfl fun k _ => by simp [euclideanOperator_apply,axis]
  have hi := Continuity.Rotation.christoffel hQ hg hp x v (axis j)
  rw [he,map_sum] at hi
  change euclideanOperator Q (Chart.christoffel (field (rotate Q g)) x v (axis j)) i = _
  rw [hi]
  have hr (v : Ambient) : EuclideanSpace.proj (𝕜 := ℝ) i v = v i := rfl
  rw [← hr,map_sum]
  simp only [Matrix.mul_apply,gamma,Matrix.of_apply,map_smul,hr,PiLp.smul_apply,smul_eq_mul,mul_comm]

theorem covar_rotate {r t : ℕ} {Q Γ Δ : Mat 3} (hQ : Qᵀ * Q = 1)
    (h : Q * Δ = Γ * Q) (W D : Entries (Fin 3) r t) :
    covar Δ (Tensor.act Qᵀ Q W) (Tensor.act Qᵀ Q D) = Tensor.act Qᵀ Q (covar Γ W D) := by
  have hh : Qᵀ * Γ = Δ * Qᵀ := by
    calc
      _ = Qᵀ * (Γ * Q) * Qᵀ := by rw [Matrix.mul_assoc,Matrix.mul_assoc,
        mul_eq_one_comm.mp hQ,Matrix.mul_one]
      _ = _ := by rw [← h,← Matrix.mul_assoc,hQ,Matrix.one_mul]
  have hu := infinitesimal_intertwine r hh
  have hl := infinitesimal_intertwine t h
  simp only [covar,Tensor.act,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul]
  apply congrArg₂ (· - ·)
  · apply congrArg₂ (· + ·) rfl
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← hu]
    simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc,hl]
    simp only [Matrix.mul_assoc]

end Curvature.Initial.StripTensor
