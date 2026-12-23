import Curvature.Strategy.Provisional.CapNorms
import Curvature.Strategy.Provisional.CapSection

/-!
# Cap bounds on the graph labels of a prefix

Definition `st:fd152-2:cap-bounds`. The pointwise rows hold at every point of the initial slice with
the operator norms of the Euclidean target and the round domain. The other rows hold on the cap of
every face, with the metric `γ_g(0)` and the frame `γ_g(0)^{-1/2}∂_y` of its graph labels. The norms
of a leaf are defined for a metric that is comparable to the plane metric. This is part of the
bounds, and the rows do not depend on the comparison constant.
-/

open Filter MeasureTheory Set Matrix
open scoped Curvature.Optical.Slab ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Dispersive.Rays (TransportedDatum)
open Heat (Profiles)
open Heat.Plane (Comparable)
open Optical
open Optical.Bootstrap (CapFields)
open Optical.NormalData (Sign)

set_option maxSynthPendingDepth 3

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-! ### The planes of the caps -/

section Plane
variable {S Λ : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {D : ℝ}

/-- With label comparison `D` the metric `γ(0)` of a face is comparable to the plane metric. -/
def FaceChart.capPlane (C : FaceChart T σ θ) (hD : 1 ≤ D) (h : C.Comparison D) (c : ℝ) :
    Comparable D where
  one_le := hD
  g y := (C.metric (0,(c,y))).bilinearComp (.inr ℝ ℝ R₂) (.inr ℝ ℝ R₂)
  smooth := by
    have hm : ContDiff ℝ ∞ fun y : R₂ => C.metric (0,(c,y)) :=
      (C.metric_smooth.spatial (zero_time T)).comp (contDiff_const.prodMk contDiff_id)
    exact contDiff_clm_apply_iff.mpr fun v => contDiff_clm_apply_iff.mpr fun w =>
      (hm.clm_apply contDiff_const).clm_apply contDiff_const
  symm y v w := C.metric_symm (zero_time T) _ _ _
  bounds y v := by
    have hc := h 0 (zero_time T) (c,y) (0,v)
    simpa using hc

theorem FaceChart.capPlane_matrix (C : FaceChart T σ θ) (hD : 1 ≤ D) (h : C.Comparison D) (c : ℝ)
    (y : R₂) : (C.capPlane hD h c).matrix y = C.sectionMatrix (0,(c,y)) := by
  have hb (i : Fin 2) : EuclideanSpace.basisFun (Fin 2) ℝ i = Sobolev.axis i :=
    EuclideanSpace.basisFun_apply ..
  refine Matrix.ext fun i j => ?_
  change _ = C.metric (0,(c,y)) (0,EuclideanSpace.basisFun (Fin 2) ℝ i)
    (0,EuclideanSpace.basisFun (Fin 2) ℝ j)
  rw [hb,hb]
  rfl

end Plane

/-! ### The cap bounds -/

variable {S Λ : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ}

/-- **Definition** `st:fd152-2:cap-bounds`. The cap bounds with `(a,C)` on the labels `L`, for the
heat profiles `p`. The fields of `T` at time zero are collected in `capArrays T σ`, and
`L.capSection σ θ c` is the cap of the face `{v_σ = c}` in its graph labels. -/
structure CapBounds (L : LabelCharts h) (p : Profiles) (a C : ℝ) : Prop where
  nonneg : 0 ≤ a
  one_le : 1 ≤ C
  first : ∀ (σ : Sign) (θ : Sphere) (x : Space),
    |T.b σ (0,x) θ - 1| + ‖angularD (fun ν => T.b σ (0,x) ν) θ‖ +
      |PhaseSlab.tau (T.phase σ) (0,x) θ| + ‖T.V σ (0,x) θ - σ.val • θ.val‖ ≤ C * a
  second : ∀ (σ : Sign) (θ : Sphere) (x : Space),
    ‖angularD (fun ν => T.V σ (0,x) ν) θ‖ + ‖PhaseSlab.roundH (fun ν => T.V σ (0,x) ν) θ‖ ≤ C
  plane : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), ∃ (K : ℝ) (P : Comparable K),
    ∀ y, P.matrix y = (L.graphChart σ θ).sectionMatrix (0,(c,y))
  rows : ∀ (σ : Sign) (θ : Sphere) (c : ℝ) {K : ℝ} (P : Comparable K),
    (∀ y, P.matrix y = (L.graphChart σ θ).sectionMatrix (0,(c,y))) →
      FaceCapRows (L.capSection σ θ c) (capArrays T σ) P p (ENNReal.ofReal (C*a))

namespace CapBounds

variable {L : LabelCharts h} {p : Profiles} {a a' C C' : ℝ} (B : CapBounds L p a C)
include B

theorem mono (ha : a ≤ a') (hC : C ≤ C') : CapBounds L p a' C' := by
  have h₀ : C*a ≤ C'*a' := mul_le_mul hC ha B.nonneg (zero_le_one.trans (B.one_le.trans hC))
  exact ⟨B.nonneg.trans ha,B.one_le.trans hC,fun σ θ x => (B.first σ θ x).trans h₀,
    fun σ θ x => (B.second σ θ x).trans hC,B.plane,
    fun σ θ c _ P hP => (B.rows σ θ c P hP).mono (ENNReal.ofReal_le_ofReal h₀)⟩

variable (σ : Sign) (θ : Sphere)

/-- The four bounds of the first pointwise row. -/
theorem pointwise (x : Space) : |T.b σ (0,x) θ - 1| ≤ C * a ∧
    ‖angularD (fun ν => T.b σ (0,x) ν) θ‖ ≤ C * a ∧
    |PhaseSlab.tau (T.phase σ) (0,x) θ| ≤ C * a ∧ ‖T.V σ (0,x) θ - σ.val • θ.val‖ ≤ C * a := by
  have hf := B.first σ θ x
  have h₁ := abs_nonneg (T.b σ (0,x) θ - 1)
  have h₂ := ContinuousLinearMap.opNorm_nonneg (angularD (fun ν => T.b σ (0,x) ν) θ)
  have h₃ := abs_nonneg (PhaseSlab.tau (T.phase σ) (0,x) θ)
  have h₄ := norm_nonneg (T.V σ (0,x) θ - σ.val • θ.val)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- The rows of a sharp cap on every face, for every comparison constant of its metric. -/
theorem sharp (c : ℝ) {K : ℝ} (P : Comparable K)
    (hP : ∀ y, P.matrix y = (L.graphChart σ θ).sectionMatrix (0,(c,y))) :
    CapFields.Rows P ((L.capSection σ θ c).capFields (capArrays T σ)) p C a :=
  (B.rows σ θ c P hP).rows

end CapBounds
end Curvature.Strategy.Provisional
