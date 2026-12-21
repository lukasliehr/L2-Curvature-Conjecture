import Curvature.Initial.ForcedStrip.Forcing.Joint.Defects
import Curvature.Initial.ForcedStrip.Forcing.Joint.Projection

/-!
# The combined divergence and the correction trace

Lemma 49.16 (`st:initial-angular:r-forcing`). Define the residual
in the fixed frame with the strip differential. Identify it with
the covector of Lemma 49.14 on the interior, where the curvature
commutation estimate applies.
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

open Continuity (frame)

def combinedDerivative (F : Phase) (g k : Field) (w : Sphere)
    (x u v z : Ambient) :=
  fderivWithin ℝ (fun y => combined F g k w y v z) (F.S w) x u -
    combined F g k w x (Chart.christoffel (field g) x u v) z -
    combined F g k w x v (Chart.christoffel (field g) x u z)

def jointResidual (F : Phase) (g k : Field) (w : Sphere) (x v : Ambient) :=
  (∑ i, combinedDerivative F g k w x (frame (g x) i) (frame (g x) i) v) -
    Annulus.covJ g k x (F.N g w x) v - (1/2:ℝ) * fderiv ℝ (Annulus.E g k) x v

def jointCorrection (F : Phase) (g k : Field) (w : Sphere)
    (d : Direction w) (x : Ambient) :=
  -F.H g w x * combined F g k w x (F.N g w x) (F.W w g d x) +
    combined F g k w x (F.alpha g w x) (F.W w g d x) +
    ∑ i, combined F g k w x (frame (g x) i)
      (F.vectorD g w (F.W w g d) x (frame (g x) i))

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

include H hx G

theorem derivative_combined (u v z : Ambient) :
    Tensor.evaluate Fin.elim0 ![u,v,z]
      (Tensor.covariantDerivative b₀ G.data.metric.toSmoothMetric (G.data.sourceTensor K) x) =
        combinedDerivative F g k w x u v z := by
  have he := G.data.derivative_twoSlots G.data.open_set hx
    (G.data.sourceTensor_smooth K (H.level_tensor O).1)
    (smooth_constant v O) (smooth_constant z O) u
  have hh : (fun y => Data.twoSlots (G.data.sourceTensor K) y
      (constant v y) (constant z y)) =ᶠ[𝓝 x] fun y => R y v z := by
    filter_upwards [(F.open_inside w).mem_nhds hx] with y hy using combined_eq H hy G v z
  rw [constant_derivative hx G,constant_derivative hx G,Levels.model_du,
    hh.fderiv_eq (𝕜 := ℝ)] at he
  refine he.trans ?_
  rw [combinedDerivative,fderivWithin_of_mem_nhds (F.strip_mem w hx)]
  exact congrArg₂ (· - ·) (congrArg (_ - ·) (combined_eq H hx G _ _))
    (combined_eq H hx G _ _)

theorem residual_eq (v : Ambient) : G.data.residual K x v = jointResidual F g k w x v := by
  obtain ⟨e,he,hb⟩ := ambient_basis x (H.ambient.data.positive x)
  have ht := divergence_constraints H hx G v
  rw [G.data.divergenceTensor_frame _ x _ e he] at ht
  have hu : (∑ i, Tensor.evaluate Fin.elim0 ![e i,e i,v]
      (Tensor.covariantDerivative b₀ G.data.metric.toSmoothMetric (G.data.sourceTensor K) x)) =
      ∑ i, combinedDerivative F g k w x (frame (g x) i) (frame (g x) i) v := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb]
    exact derivative_combined H hx G _ _ _
  rw [hu] at ht
  rw [jointResidual,ht]
  ring

theorem correction_eq :
    G.data.sourceC K (lift W) x = jointCorrection F g k w d x := by
  obtain ⟨e,he,hb⟩ := ambient_basis x (H.ambient.data.positive x)
  rw [G.data.sourceC_frame K (lift W) x e he,G.mean_eq hx hx.1,G.alpha_eq hx hx.1,
    G.normal_eq hx hx.1,jointCorrection]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg (_ * ·) (combined_eq H hx G _ _)) (combined_eq H hx G _ _)) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb,G.vectorD_eq hx hx.1 (smooth_W H d) (Y := W) (fun _ _ => rfl)]
  exact combined_eq H hx G _ _

end Joint

include H

theorem N_combined (hx : x ∈ F.inside w) :
    F.nScalar g w (fun y => combined F g k w y (F.N g w y) (F.W w g d y)) x =
      -F.divP g w (etaFlux F g k w d) x + jointResidual F g k w x (F.W w g d x) +
      jointCorrection F g k w d x + Annulus.covJ g k x (F.N g w x) (F.W w g d x) +
      (1/2:ℝ) * fderiv ℝ (Annulus.E g k) x (F.W w g d x) := by
  let G := H.open_extension (F.open_inside w) Subset.rfl
  let A := Joint.lift (F.W w g d)
  let u := fun y => F.u (y,w)
  let z : LocalLevels.level (F.inside w) u (u x) := ⟨x,hx,rfl⟩
  letI := (G.data.embedded (u x)).charted
  have he := G.data.source_normal_identity (Local.ambient k) (u x) A
    (H.level_tensor (F.inside w)).1 (Joint.smooth_W H d) z
  have hh : EqOn (fun y => G.data.combined (Local.ambient k) y
      (LocalLevels.normal (Local.ambient g) u y) (A y))
      (fun y => combined F g k w y (F.N g w y) (F.W w g d y)) (F.inside w) := by
    intro y hy
    dsimp only
    rw [G.normal_eq hy hy.1]
    exact Joint.combined_eq H hy G _ _
  refine (Bridge.action_eq hx G hh).symm.trans (he.trans ?_)
  rw [Joint.intrinsic_flux H d G (u x) z,Joint.divergence_constraints H hx G,
    Joint.residual_eq H hx G,Joint.correction_eq H d hx G]
  dsimp only [A,z,Joint.lift]
  ring

end Curvature.Initial.ForcedStrip.Forcing
