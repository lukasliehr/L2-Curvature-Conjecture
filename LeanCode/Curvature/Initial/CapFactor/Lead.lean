import Curvature.Initial.CapFactor.Kernel
import Curvature.Initial.CapFactor.Disk
import Curvature.Initial.CapFactor.Coordinates

/-!
# Rectangular control on a complete frequency cap with the scaled normal inserted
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

open Differentiate (integrand)
open Rectangular (Point box)
open CapIncrements (increment_bound)

def piece (P : Pair) (s : Side P.caps) (j : Fin 3) (x : Space) (p : Point) :=
  lift j (Y P x (frame s.center)) p

theorem piece_measurable (P : Pair) (s : Side P.caps) (j : Fin 3) (p : Point) :
    Measurable (fun x => piece P s j x p) := by
  have hn (w) : Continuous (P.G.N w) :=
    continuousOn_univ.mp (P.G.phase w).normal_regular.continuousOn
  exact ((read j).continuous.comp (((hn _).sub (hn s.center)).const_smul P.caps.scale⁻¹)).measurable

def wave (P : Pair) (s : Side P.caps) (b : Symbol P.G.R₀) (f : s.inputs) (j : Fin 3) :=
  Differentiate.T P.G.u (leading P s b j) (radial (s.rep f))

theorem wave_eq (P : Pair) (s : Side P.caps) (b : Symbol P.G.R₀) (f : s.inputs) (j : Fin 3)
    (x : Space) : wave P s b f j x = ∫ ξ in s.spectral,
      kernel P s b f x ξ * piece P s j x (coordinates P.caps (frame s.center) ξ) := by
  have he : Set.EqOn (fun ξ => normalization •
      integrand P.G.u (leading P s b j) (radial (s.rep f)) x ξ)
      (fun ξ => kernel P s b f x ξ * piece P s j x (coordinates P.caps (frame s.center) ξ))
      s.spectral := by
    intro ξ hξ
    have hc : piece P s j x (coordinates P.caps (frame s.center) ξ) =
        (increment P s j (x,unit ξ) : ℂ) := by
      change ((P.caps.scale⁻¹ • (P.G.N
        (omega P.caps (frame s.center) (coordinates P.caps (frame s.center) ξ).2) x -
          P.G.N s.center x)) j : ℂ) = _
      rw [(cap_coordinates P.caps (frame s.center) hξ.2).2]
      rfl
    dsimp only
    rw [hc,kernel,integrand,integrand,if_neg (s.ne_zero hξ),if_neg (s.ne_zero hξ),leading]
    simp only [Complex.real_smul]
    ring
  rw [← setIntegral_congr_fun s.spectral_borel he,integral_smul]
  unfold wave Differentiate.T
  congr 1
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_).symm
  simp [integrand,radial,s.rep_off f hξ]

def leadCost (C₀ c C₁ K : ℝ) :=
  4 * (1+(1:ℝ)) * (1+c)^2 * incrementCost C₁ c * 2 * K * C₀

theorem increment_nonneg {c C₁ : ℝ} (hc : 1 ≤ c) (hC : 1 ≤ C₁) :
    0 ≤ incrementCost C₁ c := by
  have hn := CapIncrements.normalCost_ge hC
  unfold incrementCost
  positivity

theorem leadCost_nonneg {C₀ c C₁ : ℝ} (hc₀ : 0 < C₀) (hc : 1 ≤ c) (hC : 1 ≤ C₁)
    (hk : 1 ≤ K) : 0 ≤ leadCost C₀ c C₁ K := by
  have hi := increment_nonneg hc hC
  unfold leadCost
  positivity

variable (h : Data P s t b D E K Cco cT A) (f : s.inputs)
include h

theorem Data.lead (j : Fin 3) :
    eLpNorm (wave P s b f j) 2 volume ≤
      ENNReal.ofReal (leadCost P.caps.C₀ P.caps.c P.C₁ K * P.caps.Λ * D) * ‖f.val‖ₑ := by
  have hc := zero_lt_one.trans_le P.caps.radius
  have hi := increment_nonneg P.caps.radius P.C₁_ge
  have h₀ := P.caps.C₀_pos
  have hl := P.caps.Λ_pos
  have hk := zero_lt_one.trans_le h.one
  have hd := zero_lt_one.trans_le h.size
  have hm : 0 ≤ 2 * (K * D) * (P.caps.C₀ * P.caps.Λ) * ‖f.val‖ := by positivity
  rw [show wave P s b f j = _ from funext (wave_eq P s b f j)]
  refine (Rectangular.estimate_slices one_pos hc hi hm s.spectral_borel
    (measurable_coordinates P.caps _) (maps _ s) (kernel_measurable P s b f)
    (kernel_integrable P s b f) (fun _ hJ hs => h.restricted f hJ hs)
    (fun p _ => piece_measurable P s j p)
    (fun x => rectangle hc.le (increment_bound P h.normal x (frame s.center)) j)).trans_eq ?_
  have hL := leadCost_nonneg h₀ P.caps.radius P.C₁_ge h.one
  rw [← ofReal_norm,← ENNReal.ofReal_mul (by positivity)]
  unfold leadCost
  congr 1
  ring

end Curvature.Initial.CapFactor
