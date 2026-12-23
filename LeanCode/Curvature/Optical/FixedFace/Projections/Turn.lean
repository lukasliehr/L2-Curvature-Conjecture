import Curvature.Optical.FixedFace.Projections.Face

/-!
# The rotation of V along the face

For `st:fd109-1:projection-derivatives`. The vector `w_X = ∇^E_X V` of the projection bound is
the slice derivative of the unit normal in `st:first-optical:cylinder-comparison`. So on the face
`w_X` is dual to `θ(X,·)` for a section vector X and dual to `κ̄` for `X = L`.
-/

open Filter Function Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Projection

open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open Heat.Plane (X)
open NormalizedPhase (Product)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
    (hs : s ∈ Ioc 0 S) {z : Base}

local notation "A" => NormalizedPhase.Interval.model
local notation "𝓐" => C.cylinder v hs
local notation "ν" => Cylinder.N A (metric B) (clock B) C.u

/-- The slice derivative of the unit normal along the face is `w_X`. -/
theorem turn_link (hz : z ∈ domain s) (W : Base) :
    dι (C.face v z) ((𝓐).nablaE ((𝓐).restrict ν) z W) =
      (0,turn C (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) (domain s) z W)) := by
  have h₁ : dι (C.face v z) ((𝓐).nablaE ((𝓐).restrict ν) z W) = dι (C.face v z)
      ((𝓐).project (C.face v z) ((𝓐).full ((𝓐).restrict ν) z W)) :=
    congrArg (dι (C.face v z)) ((𝓐).nablaE_full hz _ W)
  have h₂ : dι (C.face v z) ((𝓐).full ((𝓐).restrict ν) z W) = dι (C.face v z)
      ((𝓐).metric.vectorDerivative ν (C.face v z) ((𝓐).push z W)) :=
    congrArg (dι (C.face v z)) ((𝓐).full_restrict (Y := ν) (𝓐).N_smooth hz W)
  have h₃ : dι (C.face v z) ((𝓐).metric.vectorDerivative ν (C.face v z) ((𝓐).push z W)) =
      B.derivative (fun z => ((0:ℝ),V B C.U z)) (incl (C.face v z))
        (dι (C.face v z) ((𝓐).push z W)) :=
    connection B (NormalizedPhase.smooth_postcomp (a := fun y : ChartSpace => ((0:ℝ),y))
      C.V_smooth isOpen_univ (fun _ _ => mem_univ _)
        (contDiff_const.prodMk contDiff_id).contDiffOn) (fun q => C.N_cylinder q) (C.face v z)
          ((𝓐).push z W)
  have h₄ : dι (C.face v z) ((𝓐).push z W) = fderivWithin ℝ (C.faceIn v) (domain s) z W :=
    C.face_deriv v hs hz W
  rw [h₁,slice_projection,h₂,h₃,h₄,C.incl_face v (Charts.times_mem hs hz)]
  rfl

/-- If `w_X` is dual to a covector then its length is the length of the covector. -/
theorem turnLength_dual (hz : z ∈ domain s) {W : Base} {ℓ : X → ℝ}
    (h : (𝓐).nablaE ((𝓐).restrict ν) z W = (𝓐).lift z ((𝓐).sharp z ℓ)) :
    turnLength (s := s) C v z W ^ 2 = ∑ i, ℓ ((𝓐).axes z i) ^ 2 := by
  have h' : ((0:ℝ),turn C (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) (domain s) z W)) =
      (0,slope C v z ((𝓐).sharp z ℓ)) := (turn_link C v hs hz W).symm.trans
    ((congrArg (dι (C.face v z)) h).trans (C.cylinder_lift v hs hz _))
  have ht : turn C (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) (domain s) z W) =
      slope C v z ((𝓐).sharp z ℓ) := (Prod.mk.inj h').2
  have hp := (screenFrame_pair C v hs hz).ortho
  have he : slope C v z ((𝓐).sharp z ℓ) = ∑ i, ℓ ((𝓐).axes z i) • screenFrame C v hs z i := by
    rw [Cylinder.Data.sharp,map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hq : B.g (C.faceIn v z) (slope C v z ((𝓐).sharp z ℓ)) (slope C v z ((𝓐).sharp z ℓ)) =
      ∑ i, ℓ ((𝓐).axes z i) ^ 2 := by
    rw [he]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,hp,mul_ite,mul_one,
      mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,sq]
  rw [turnLength,length,ht,hq,Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

/-- For a section vector x the length of `w` is the length of `θ(x,·)`. -/
theorem turnLength_screen (hz : z ∈ domain s) (x : X) :
    turnLength (s := s) C v z (0,x) ^ 2 = ∑ i, (𝓐).θ z x ((𝓐).axes z i) ^ 2 :=
  turnLength_dual C v hs hz ((𝓐).normal_screen_eq hz x)

/-- For the null generator the length of `w` is the length of `κ̄`. -/
theorem turnLength_generator (hz : z ∈ domain s) :
    turnLength (s := s) C v z ((𝓐).generator z) ^ 2 = ∑ i, (𝓐).κBar z ((𝓐).axes z i) ^ 2 :=
  turnLength_dual C v hs hz ((𝓐).normal_generator_eq hz)

end Curvature.Optical.FixedFace.Projection
