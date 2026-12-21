import Curvature.Initial.ForcedStrip.Levels
import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Source
import Curvature.Initial.Structure.Reduction
import Curvature.Hypersurface.SignedTraces

/-!
# Cartesian and regular-level forms of the combined source

Lemma 49.16 (`st:initial-angular:r-forcing`). Differentiate k on the
two constant Cartesian slots and identify the intrinsic expression
with the actual strip derivative. The orthonormal metric frame is
the one used to state both constraint defects.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field form_symm)
open VectorTrace (covTwo)
open Low (kArray)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} (H : Datum τ CL ε g k F) (d : Direction w)

namespace Joint
open LocalLevels (Data normal normalAction level)
open Continuity (frame invRoot)

variable (hx : x ∈ F.inside w)
    (G : Levels.Extension F g w (F.inside w) (fun y => F.u (y,w)))

local notation "I" => 𝓘(ℝ,Ambient)
local notation "M" => Local.ambient g
local notation "K" => Local.ambient k
local notation "φ" => (fun y => F.u (y,w))
local notation "O" => F.inside w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "R" => combined F g k w
local notation "b₀" => finBasis ℝ Ambient

def constant (v : Ambient) : TangentField Ambient Ambient := fun _ => v

theorem smooth_constant (v : Ambient) (U : Set Ambient) : SmoothOn (constant v) U :=
  contMDiffOn_vectorSpace_iff_contDiffOn.mpr contDiffOn_const

theorem ambient_basis {g : Field} (x : Ambient) (hp : (g x).PosDef) :
    ∃ b : Basis (Fin 3) ℝ (TangentSpace I x),
      Observer.OrthoFrame (Local.ambient g x).toBilinForm b ∧
        ∀ i, b i = frame (g x) i := by
  let e := frame (g x)
  have he (i j) : form (g x) (e i) (e j) = if i = j then 1 else 0 := by
    unfold e frame
    rw [Continuity.frame_pairing hp]
    simp [Sobolev.axis,EuclideanSpace.inner_single_right,eq_comm]
  have hi : LinearIndependent ℝ e := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc i
    have hu := congrArg (form (g x) (e i)) hc
    simpa only [map_sum,map_smul,smul_eq_mul,he,mul_ite,mul_zero,
      Fintype.sum_ite_eq,map_zero,mul_one] using hu
  let b := basisOfLinearIndependentOfCardEqFinrank hi finrank_euclideanSpace.symm
  have hb : ⇑b = e := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨b,?_,fun i => congrFun hb i⟩
  intro i j
  change form (g x) (b i) (b j) = _
  rw [hb]
  exact he i j

include G hx

theorem constant_derivative (v z : Ambient) :
    G.data.metric.vectorDerivative (constant z) x v =
      Chart.christoffel (field g) x v z := by
  rw [G.vectorD_eq hx hx.1 (smooth_constant z O) (Y := fun _ => z) (fun _ _ => rfl)]
  simp [Phase.vectorD]

omit G hx in
theorem twoSlots_k (k : Field) (x v z : Ambient) :
    Data.twoSlots (Tensor.ofFormField (Local.ambient k)) x v z = form (k x) v z := by
  letI := tangent_finite I x
  rw [Data.twoSlots,Tensor.ofFormField,Optical.bilinear_ofBilinear]
  rfl

include H

theorem k_derivative (v z t : Ambient) :
    Tensor.evaluate Fin.elim0 ![v,z,t]
      (Tensor.covariantDerivative b₀ G.data.metric.toSmoothMetric (Tensor.ofFormField K) x) =
        Chart.formD (field g) (field k) x v z t := by
  have hk := (contDiffOn_univ.mp
    (RicciCoordinates.field_regular H.ambient.data.tensor.contDiffOn)).differentiable (by simp) x
  have he := G.data.derivative_twoSlots G.data.open_set hx (H.level_tensor O).1
    (smooth_constant z O) (smooth_constant t O) v
  have ht := DFunLike.congr_fun
    (Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hk.hasFDerivAt z) t).fderiv v
  rw [constant_derivative hx G,constant_derivative hx G,Levels.model_du] at he
  simp only [constant,twoSlots_k] at he
  rw [Chart.formD_apply hk,← sub_sub]
  exact he.trans (congrArg (fun r => r - field k x (Chart.christoffel (field g) x v z) t -
    field k x z (Chart.christoffel (field g) x v t)) ht)

theorem normalK_eq (v z : Ambient) :
    G.data.normalK K x v z = covTwo (F.tensorN g w (kArray k) x) v z := by
  letI := tangent_finite I x
  rw [Data.normalK,Data.normalKTensor,Optical.bilinear_apply,Tensor.covAlong,
    ← Tensor.covariantDerivative_insert,Optical.value_insert]
  change Tensor.evaluate Fin.elim0 ![LocalLevels.normal M φ x,v,z]
    (Tensor.covariantDerivative b₀ G.data.metric.toSmoothMetric (Tensor.ofFormField K) x) = _
  refine (k_derivative H hx G (LocalLevels.normal M φ x) v z).trans ?_
  rw [G.normal_eq hx hx.1,Phase.tensorN,FirstNormal.derivative_kArray H hx.1]

theorem combined_eq (v z : Ambient) :
    G.data.combined K x v z = R x v z := by
  rw [G.data.combined_apply,normalK_eq H hx G,G.ricci_eq]
  rfl

end Joint
end Curvature.Initial.ForcedStrip.Forcing
