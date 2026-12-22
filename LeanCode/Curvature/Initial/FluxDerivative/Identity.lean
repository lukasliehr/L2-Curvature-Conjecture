import Curvature.Initial.FluxDerivative.Components
import Curvature.Initial.LapseBridge.Divergence
import Curvature.Initial.LapseBridge.Action

/-!
# Time derivative of the tangential flux covector

Lemma `st:fd069-2:differentiated`. Treat j as the label of one
fixed ambient field. The divergence is of the corresponding leaf
one-form. The normal connection term for that field is in U.
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.FluxDerivative
open Parabolic.Graph (Field Ambient Label Plane Φ slope speed)
open RicciCoordinates (Mat form field)
open Continuity (times box frame length)
open Local (rotate)
open Sobolev (axis)
local notation "I" => 𝓘(ℝ,Ambient)
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open LapseBridge (g k phase ambient tensor levels N chart k_regular smoothData
  X Xj Z J M ρ a β A mem before leaf X_eq Z_eq smooth_Z time p F dF)
open NormalLapseEstimate (R₀ W defectSize)
open Continuity (derivativeLength tensorLength ricciLength)
open SpatialBounds (thetaSize vLength partialLength)
open BranchEnergy (Scalar spatial)

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)

def contraction (j : Fin 2) (x : Ambient) :=
  LapseBridge.T H x (N H x) (Z H j x)

def tangential (i j : Fin 2) : Scalar := fun s y =>
  ∑ r, A H i r s y * M H r j s y

def densityFlux (i j : Fin 2) : Scalar := fun s y =>
  ρ H s y * tangential H i j s y

theorem contraction_eq (j : Fin 2) {s : ℝ} (hs : s < LapseBridge.c H) (y : Plane) :
    contraction H j (X H s y) = -J H j s y := by
  rw [contraction,Z_eq H j hs,J,neg_neg]

variable {s : ℝ} (hs : s < LapseBridge.c H) (y : Plane)
include hs

theorem time_eq (j : Fin 2) :
    time (fun t z => contraction H j (X H t z)) s y = -time (J H j) s y := by
  have he : (fun t => contraction H j (X H t y)) =ᶠ[𝓝 s] -(fun t => J H j t y) :=
    (gt_mem_nhds hs).mono fun _ ht => contraction_eq H j ht y
  rw [time,time,he.deriv_eq,deriv.neg]

theorem action (j : Fin 2) :
    a H s y * LocalLevels.normalAction (ambient H) (phase H) (contraction H j) (X H s y) =
      -time (J H j) s y - ∑ i, β H i s y * spatial i (J H j s) y := by
  have hv := LapseBridge.smooth_T_apply H (levels H).smooth_normal (smooth_Z H j)
  rw [LapseBridge.normal_action H (contraction H j) hv hs y,time_eq H hs y j]
  have he : (fun z => contraction H j (X H s z)) = -(J H j s) :=
    funext (contraction_eq H j hs)
  rw [he]
  simp only [spatial,fderiv_neg,neg_apply,mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem divergence (j : Fin 2) :
    letI := ((levels H).embedded s).charted
    (levels H).divForm s ((levels H).eta (tensor H) s (Z H j)) (leaf H hs y) =
      (ρ H s y)⁻¹ * ∑ i, spatial i (densityFlux H i j s) y := by
  letI := ((levels H).embedded s).charted
  have hv := LapseBridge.div_eta H (Z H j) (smooth_Z H j) hs y
  have hh (i : Fin 2) :
      (fun z => ρ H s z * ∑ r, A H i r s z *
        LapseBridge.T H (X H s z) (Xj H r s z) (Z H j (X H s z))) = densityFlux H i j s := by
    funext z
    simp only [densityFlux,tangential,M,Z_eq H j hs]
  simp only [hh] at hv
  rw [← hv,inv_mul_cancel_left₀ (LapseBridge.ρ_pos H s y).ne']

theorem source (j : Fin 2) :
    LocalLevels.normalAction (ambient H) (phase H) (contraction H j) (X H s y) =
      U H j s y - (ρ H s y)⁻¹ * ∑ i, spatial i (densityFlux H i j s) y := by
  letI := ((levels H).embedded s).charted
  have hh := (levels H).source_normal_identity (tensor H) s (Z H j)
    (k_regular H) (smooth_Z H j) (leaf H hs y)
  rw [divergence H hs y j,sub_add_eq_add_sub] at hh
  refine hh.trans ?_
  unfold U
  rw [show (leaf H hs y).val = X H s y from rfl,Z_eq H j hs y]

theorem J_time (j : Fin 2) :
    time (J H j) s y = a H s y * (ρ H s y)⁻¹ * (∑ i, spatial i (densityFlux H i j s) y) -
      (∑ i, β H i s y * spatial i (J H j s) y) - a H s y * U H j s y := by
  have hh := action H hs y j
  rw [source H hs y j] at hh
  linarith only [hh]

end Curvature.Initial.FluxDerivative
