import Curvature.Initial.ForcedStrip.Forcing.Joint.ClosedSource
import Curvature.Geometry.TensorEvaluation

/-!
# Pointwise cancellation estimate for the differentiated source

Lemma 49.16 (`st:initial-angular:r-forcing`). Convert the geometric
norm in the combined constraint estimate to the actual strip
lengths. The right side no longer differentiates Ricci.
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

open Continuity (length derivativeLength ricciLength)
open Low (vectorSize)
open Norms (magnitude)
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

include G

theorem form_norm_eq (x : Ambient) (A : BilinearField I Ambient)
    (V : AmbientTensor 0 2) (ha : ∀ u v : Ambient, A x u v = covTwo V u v) :
    G.data.metric.tensorNorm (Tensor.ofFormField A x) = Norms.length (g x) V := by
  obtain ⟨e,he,hb⟩ := ambient_basis x (G.positive x)
  rw [G.data.form_norm A e he,DivCurl.blockNorm]
  simp only [Data.values₂,Matrix.of_apply,hb,ha]
  rw [← FirstNormal.covTwo_frame (G.positive x),Real.sqrt_sq (Norms.length_nonneg _ _)]

theorem ricci_norm (x : Ambient) :
    G.data.metric.tensorNorm (G.data.metric.ricciJetTensor 0 x) = ricciLength g x := by
  obtain ⟨e,he,hb⟩ := ambient_basis x (G.positive x)
  letI := tangent_finite I x
  have ho : ∀ i j, G.data.metric.flat x (e i) (e j) = if i = j then 1 else 0 := he
  rw [IsRiemannian.tensorNorm,DivCurl.tensorNorm_block ho,DivCurl.blockNorm,
    ricciLength,Continuity.norm₂]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => congrArg (·^2) ?_)
  rw [DivCurl.tensorBlock,Matrix.of_apply,Tensor.components_eq_evaluate,← Tensor.covariant_apply,
    SmoothMetric.ricciJetTensor,LinearEquiv.apply_symm_apply,
    show e ∘ ![i,j] = ![e i,e j] by funext l; fin_cases l <;> rfl,hb,hb]
  exact G.ricci_eq x _ _

include H hx

theorem derivative_norm :
    G.data.metric.tensorNorm (Tensor.covariantDerivative b₀ G.data.metric.toSmoothMetric
      (Tensor.ofFormField K) x) = F.tensorDLength g w (kArray k) x := by
  obtain ⟨e,he,hb⟩ := ambient_basis x (G.positive x)
  rw [G.data.derivative_norm K e he,← FirstNormal.derivativeLength_eq H hx.1,
    derivativeLength,Continuity.norm₃,DivCurl.threeNorm]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
      congrArg (·^2) ?_)
  simp only [Data.derivative₃,hb]
  exact k_derivative H hx G _ _ _

theorem residual_bound (v : Ambient) :
    |jointResidual F g k w x v| ≤ 324 *
      ((magnitude g (F.thetaArray g w) x + vectorSize g (F.alpha g w) x +
        magnitude g (kArray k) x) * F.tensorDLength g w (kArray k) x +
        magnitude g (kArray k) x * ricciLength g x) * length (g x) v := by
  have hb := G.data.residual_bound (k := K) (H.level_tensor O).1 hx
  have hv := G.data.metric.oneForm_le ((Tensor.oneFormEquiv _).symm
    (G.data.residual K x)) v
  rw [LinearEquiv.apply_symm_apply,residual_eq H hx G] at hv
  have ht := form_norm_eq G x G.data.theta (F.thetaArray g w x) (fun u z => by
    rw [G.theta_eq hx hx.1,VectorTrace.Elliptic.covTwo_theta]
    rfl)
  have hk := form_norm_eq G x K (kArray k x) (fun _ _ => rfl)
  rw [ht,hk,derivative_norm H hx G,ricci_norm G x,G.alpha_eq hx hx.1] at hb
  exact hv.trans (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))

end Joint
end Curvature.Initial.ForcedStrip.Forcing
