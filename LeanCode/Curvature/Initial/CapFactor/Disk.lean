import Curvature.Initial.CapFactor.Basic

/-!
# A cap increment as a rectangular multiplier with a dummy radial coordinate
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapFactor
open Angular (Sphere Space)
open CapArea (Plane Frame frame)
open StructuredSymbol (Pair Symbol S1 S2 S3 weighted)
open DiagonalCaps (Geometry Caps Side)
open Differentiate (unit radial normalization)
open Inversion (Amplitude Seed)
open RicciCoordinates (Mat form)
open CapTests (Z q Transverse NormalHessian)
open CapIncrements (omega Y incrementCost)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {P : Pair} {s t : Side P.caps} {b : Symbol P.G.R₀}
    {D E K Cco cT : ℝ} {A : Mat 3}

open Coercivity (velocity)
open Rectangular (Point Controlled Partial)
open CapIncrements (Bound)

def read (j : Fin 3) : Space →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj j)

theorem read_le (j : Fin 3) (x : Space) : ‖read j x‖ ≤ ‖x‖ :=
  (Complex.norm_real _).trans_le (PiLp.norm_apply_le x j)

def lift (j : Fin 3) (f : Plane → Space) (p : Point) := read j (f p.2)

variable {j : Fin 3} {f : Plane → Space} {R C : ℝ}

theorem controlled (hc : ∀ z ∈ closedBall (0:Plane) R, ContinuousAt f z)
    (hb : ∀ z ∈ closedBall (0:Plane) R, ‖f z‖ ≤ C) :
    Controlled 0 1 R C (lift j f) :=
  ⟨fun _ hp => ((read j).continuous.continuousAt.comp
      ((hc _ hp.2).comp continuousAt_snd)).continuousWithinAt,
    fun _ hp => (read_le j _).trans (hb _ hp.2)⟩

theorem dummy (f : Plane → Space) : Partial 0 1 R 0 (lift j f) 0 := by
  intro u _
  have he : (fun t : ℝ => lift j f (u + t • Rectangular.axis 0)) = fun _ => lift j f u := by
    funext t
    change read j (f (u.2 + t • (0:Plane))) = read j (f u.2)
    rw [smul_zero,add_zero]
  rw [he]
  exact hasDerivAt_const _ _

theorem angular_partial (i : Fin 2)
    (hd : ∀ z ∈ closedBall (0:Plane) R, DifferentiableAt ℝ f z) :
    Partial 0 1 R i.succ (lift j f) (lift j (velocity f (axis i))) := by
  intro u hu
  have he : Rectangular.axis i.succ = (0,axis i) := by fin_cases i <;> rfl
  have ht := (((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add u.2)
  rw [one_smul] at ht
  rw [he]
  have hh : DifferentiableAt ℝ f (u.2 + (0:ℝ) • axis i) := by
    rw [zero_smul,add_zero]
    exact hd u.2 (ball_subset_closedBall hu.2)
  have hc := (read j).hasFDerivAt.comp_hasDerivAt 0 (hh.hasFDerivAt.comp_hasDerivAt 0 ht)
  simp only [Function.comp_def,zero_smul,add_zero] at hc
  exact hc

theorem rectangle (hr : 0 ≤ R) (h : Bound R C f) (j : Fin 3) : Nonempty (Rectangular.Bounds 0 1 R C (lift j f)) := by
  have hc : 0 ≤ C := by
    exact (norm_nonneg _).trans (h.value _ (mem_closedBall_self hr))
  have hz : Controlled 0 1 R C 0 := ⟨continuousOn_const,fun _ _ => by simpa using hc⟩
  have hh (i : Fin 2) (z) (hs : z ∈ closedBall (0:Plane) R) :
      ContDiffAt ℝ ∞ (velocity f (axis i)) z :=
    ((h.smooth z hs).fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply contDiffAt_const
  have hd (z) (hs : z ∈ closedBall (0:Plane) R) :=
    (h.smooth z hs).differentiableAt (by simp)
  have h₂ (z) (hs : z ∈ closedBall (0:Plane) R) :
      ContDiffAt ℝ ∞ (velocity (velocity f (axis 1)) (axis 0)) z :=
    ((hh 1 z hs).fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply contDiffAt_const
  exact ⟨⟨0,lift j (velocity f (axis 0)),lift j (velocity f (axis 1)),0,0,
    lift j (velocity (velocity f (axis 1)) (axis 0)),0,dummy _,angular_partial 0 hd,angular_partial 1 hd,
    dummy _,dummy _,angular_partial 0 (fun z hz => (hh 1 z hz).differentiableAt (by simp)),dummy _,
    controlled (fun z hz => (h.smooth _ hz).continuousAt) h.value,hz,
    controlled (fun z hz => (hh 0 z hz).continuousAt) (fun z hz => h.first z hz 0),
    controlled (fun z hz => (hh 1 z hz).continuousAt) (fun z hz => h.first z hz 1),hz,hz,
    controlled (fun z hz => (h₂ z hz).continuousAt) (fun z hz => h.second z hz 0 1),hz⟩⟩

end Curvature.Initial.CapFactor
