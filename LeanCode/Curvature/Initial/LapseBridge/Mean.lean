import Curvature.Initial.LapseBridge.Action

/-!
# The phase equation on the full open extension

Identify the graph trace directly there. The differentiated phase
identity can then be applied at both caps without extending an
equation known only on the interior.
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ContDiff Topology Real InnerProductSpace Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.LapseBridge
open Parabolic
open Parabolic.Graph (Field Ambient Label Plane Φ speed slope strip labels)
open RicciCoordinates (Mat form)
open Continuity (times box Incoming)
open Local (rotate)
open BranchEnergy (Scalar spatial)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)

open Atlas
open Continuity (projected projection projected_gram expand_projection)
open RicciCoordinates (form_apply)
local notation "D" => levels H

variable {s : ℝ} (hs : s < c H)

include hs in
theorem derivative_axis (y : Plane) (i : Fin 2) :
    (D).metric.vectorDerivative (N H) (X H s y) (Xj H i s y) =
      Graph.nabla (g H) (f H) i (Parabolic.Graph.normal (g H) (f H)) (s,y) := by
  let χ := OpenPartialHomeomorph.refl Ambient
  have hχ : χ ∈ maximalAtlas I ∞ Ambient := chart_mem_maximalAtlas (X H s y)
  have hc (z : Ambient) : z ∈ χ.source := trivial
  have hid {z : Ambient} (v : TangentSpace I z) :
      differential hχ (hc z) v = (v : Ambient) := by
    change mfderiv I I (id : Ambient → Ambient) z v = _
    rw [mfderiv_id]
    rfl
  have hd := ((D).smooth_normal.contMDiffAt ((D).open_set.mem_nhds
    (mem H hs y))).mdifferentiableAt (by simp)
  have hn := differentiableAt_vectorCoords hχ (hc (X H s y)) hd
  have he : (fun z => Parabolic.Graph.normal (g H) (f H) (s,z)) =
      vectorCoords χ (N H) ∘ (fun z => Φ (f H) (s,z)) := by
    funext z
    change _ = vectorCoords χ (N H) (χ (X H s z))
    rw [vectorCoords_apply hχ (hc _),hid]
    exact (normal_eq H hs z).symm
  have hh := ((chart H).rising.spatial.contDiff_graph hs).differentiable one_ne_zero y
  have he' := (hh.hasFDerivAt.hasLineDerivAt (axis i)).unique
    ((chart H).rising.spatial.graph_derivative hs y i)
  have hp : Graph.spatial i (Parabolic.Graph.normal (g H) (f H)) (s,y) =
      fderiv ℝ (vectorCoords χ (N H)) (X H s y) (Xj H i s y) := by
    change lineDeriv ℝ (fun z => Parabolic.Graph.normal (g H) (f H) (s,z)) y (axis i) = _
    rw [he]
    have hcomp := hn.hasFDerivAt.comp y (f := fun z => Φ (f H) (s,z)) hh.hasFDerivAt
    rw [(hcomp.hasLineDerivAt (axis i)).lineDeriv,ContinuousLinearMap.comp_apply,he']
    rfl
  have hcov := (D).metric.toSmoothMetric.vectorDerivative_inChart hχ (hc (X H s y)) hd
    (Xj H i s y)
  rw [hid,hid,hid,Temporal.Interior.coefficients_refl] at hcov
  rw [Graph.nabla,hp,Graph.connection_eq_christoffel (smoothData H).patch.metric₂
    (smoothData H).metric.contDiffOn (mem_univ _),← normal_eq H hs y]
  exact hcov

include hs in
theorem theta_projected (y : Plane) (v w : Ambient) :
    (D).theta (X H s y) v w = form (Graph.theta (g H) (f H) (s,y))
      (projected (g H) (f H) (s,y) v) (projected (g H) (f H) (s,y) w) := by
  let z := X H s y
  have he (v : Ambient) :
      LocalLevels.proj (ambient H) (phase H) z v =
      ∑ i, projected (g H) (f H) (s,y) v i • (Xj H i s y : TangentSpace I z) := by
    have hn : LocalLevels.normal (ambient H) (phase H) z =
        Parabolic.Graph.normal (g H) (f H) (s,y) := normal_eq H hs y
    rw [LocalLevels.proj_apply,hn]
    exact (expand_projection (f := f H) (w := (s,y)) (smoothData H).positive v).symm
  rw [LocalLevels.Data.theta_apply,he v,he w]
  conv_rhs => rw [form_apply]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,derivative_axis H hs,
    Graph.theta,Matrix.of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (mul_assoc _ _ _).symm.trans ((mul_comm _ _).trans (congrArg (_ * ·) (mul_comm _ _)))

include hs in
theorem mean_eq (y : Plane) :
    (D).mean (X H s y) = Graph.mean (g H) (f H) (s,y) := by
  rw [PrefixLevels.frame_mean D _ ((smoothData H).positive _),Graph.mean,Parabolic.Graph.trace]
  simp_rw [theta_projected H hs,form_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← Finset.mul_sum,mul_comm]
    exact congrArg (· * _) (projected_gram (f := f H) (w := (s,y)) (smoothData H).positive i j)

theorem phase_relation (x : Ambient) (hx : x ∈ U H) :
    (D).mean x - LocalLevels.normalPart (ambient H) (tensor H) (phase H) x =
      1 - LocalLevels.lapse (ambient H) (phase H) x := by
  obtain ⟨⟨t,z⟩,hw,rfl⟩ := hx
  have hh := (geometry H).phase_equation _ ((chart H).maps hw)
  rw [(chart H).left hw,(chart H).rising.lapse_value _ hw] at hh
  change (D).mean (X H t z) - LocalLevels.normalPart _ _ _ (X H t z) =
    1 - LocalLevels.lapse _ _ (X H t z)
  have hn : LocalLevels.normal (ambient H) (phase H) (X H t z) =
      Parabolic.Graph.normal (g H) (f H) (t,z) := normal_eq H hw.1 z
  rw [mean_eq H hw.1 z,LocalLevels.normalPart,hn,lapse_eq H hw.1 z]
  exact hh

end Curvature.Initial.LapseBridge
