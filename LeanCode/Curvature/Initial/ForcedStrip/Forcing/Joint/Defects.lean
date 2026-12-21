import Curvature.Initial.ForcedStrip.Forcing.Joint.Metric
import Curvature.Extension.Classical.Boundary.Weak.Source

/-!
# Both differentiated constraint defects

Lemma 49.16 (`st:initial-angular:r-forcing`). The divergence of the
combined source includes the covariant derivative of the momentum
one-form and half the differential of the scalar defect. Use the actual
global fields from (S1) for both terms.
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

include H

theorem smooth_momentum : ContDiff ℝ ∞ (Annulus.J g k) :=
  contDiffOn_univ.mp (Extension.Classical.Boundary.divergence_smooth
    (Ω := ⊤) H.ambient.data.metric.contDiffOn H.ambient.data.tensor.contDiffOn
    (fun z _ => H.ambient.data.positive z))

include G

theorem energy_eq (z : Ambient) :
    G.data.energy K z = Annulus.E g k z := by
  obtain ⟨e,he,hb⟩ := ambient_basis z (H.ambient.data.positive z)
  have hc : OpenPartialHomeomorph.refl Ambient ∈ maximalAtlas I ∞ Ambient :=
    chart_mem_maximalAtlas z
  have hh := (Hypersurface.traces_inChart G.data.metric.toSmoothMetric hc
    (show z ∈ (OpenPartialHomeomorph.refl Ambient).source from trivial)).2
  rw [Temporal.Interior.coefficients_refl] at hh
  rw [Data.energy,H.ambient.scalar_defect,hh,G.data.form_norm K e he]
  simp only [DivCurl.blockNorm,Data.values₂,Matrix.of_apply,hb,Continuity.tensorLength,
    Continuity.norm₂]
  rfl

include hx

theorem divK_eq (v : Ambient) :
    G.data.divK K x v = ⟪Annulus.J g k x,v⟫ := by
  obtain ⟨e,he,hb⟩ := ambient_basis x (H.ambient.data.positive x)
  rw [Data.divK,Data.divKTensor,G.data.divergenceTensor_frame _ x _ e he,
    H.ambient.momentum_defect]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb]
  exact k_derivative H hx G _ _ _

theorem momentum_derivative (v : Ambient) :
    Tensor.oneFormEquiv _ (Tensor.covAlong b₀ G.data.metric.toSmoothMetric
      (LocalLevels.normal M φ) (G.data.divKTensor K) x) v =
        Annulus.covJ g k x (N x) v := by
  have hd := Tensor.smooth_covariantDerivative G.data.metric.toSmoothMetric G.data.open_set
    (H.level_tensor O).1
  have hj : Tensor.RegularOn b₀ ∞ (G.data.divKTensor K) O :=
    (G.data.metric.toSmoothMetric.smooth_raiseSlot b₀ 0 (0 : Fin 2).succ hd).contract 0 0
  have he := Tensor.covAlong_oneForm G.data.metric.toSmoothMetric (LocalLevels.normal M φ)
    G.data.open_set hx hj (smooth_constant v O)
  let L : Ambient →L[ℝ] ℝ := form 1 v
  have hl (u : Ambient) : L u = ⟪u,v⟫ := (Parabolic.Graph.form_one v u).trans (real_inner_comm ..)
  have hu : (fun y => G.data.divK K y v) =ᶠ[𝓝 x] L ∘ Annulus.J g k := by
    filter_upwards [(F.open_inside w).mem_nhds hx] with y hy
    exact (divK_eq H hy G v).trans (hl _).symm
  have hm := (L.hasFDerivAt.comp x ((smooth_momentum H).differentiable (by simp) x).hasFDerivAt).fderiv
  change _ = mvfderiv I (fun y => G.data.divK K y v) x (LocalLevels.normal M φ x) -
    G.data.divK K x (G.data.metric.vectorDerivative (constant v) x
      (LocalLevels.normal M φ x)) at he
  rw [G.normal_eq hx hx.1,Levels.model_du,hu.fderiv_eq (𝕜 := ℝ),hm,constant_derivative hx G,
    divK_eq H hx G,ContinuousLinearMap.comp_apply,hl] at he
  exact he

theorem divergence_constraints (v : Ambient) :
    Tensor.oneFormEquiv _ (G.data.divergenceTensor (G.data.sourceTensor K) x) v =
      G.data.residual K x v + Annulus.covJ g k x (N x) v +
        (1/2:ℝ) * fderiv ℝ (Annulus.E g k) x v := by
  rw [Data.residual,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.coe_coe,momentum_derivative H hx G,funext (energy_eq H G),Levels.model_du]
  ring

end Joint
end Curvature.Initial.ForcedStrip.Forcing
