import Curvature.Optical.Bootstrap.Low.Lapse
import Curvature.Calculus.ClosedFlow.Spatial
import Curvature.Wave.Background.Interval

/-!
# The localized terminal integral on the plane

For `st:fd112-2:weak-ray` the time interval stays fixed while
differentiating in space. Joint regularity up to both caps gives
smooth spatial dependence and the integral formula for the first
derivative. No bound at spatial infinity enters this argument.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.WeakRay

open Sharp (X Cutoff)
open Sharp.Frame (ListSpace)
open Sobolev (axis)
open Heat (Profiles)

variable {s K₀ h η : ℝ} {C : Cutoff} {p : Profiles} (A : SmallFace C p K₀ h η s)
    {r : ℕ} {θ : X → ℝ} {F : PlaneEvent → ListSpace r}

def terminal (θ : X → ℝ) (F : PlaneEvent → ListSpace r) (x : X) :=
  ∫ t in Icc 0 s, A.setting.n (t,x) * ‖θ x • F (t,x)‖ ^ 2

theorem terminal_compact (hk : HasCompactSupport θ) (F : PlaneEvent → ListSpace r) :
    HasCompactSupport (terminal A θ F) := by
  refine HasCompactSupport.intro hk fun x hx => ?_
  simp [terminal,image_eq_zero_of_notMem_tsupport hx]

private theorem integral_smooth {f : PlaneEvent → ℝ} (hs : 0 < s)
    (hf : ContDiffOn ℝ ∞ f (Planar.strip s)) :
    ContDiff ℝ ∞ (fun x => ∫ t in Icc 0 s, f (t,x)) := by
  have hh := Calculus.spatial_parameter_integral isOpen_univ hs.le
    (Calculus.ClosedFlow.slab_spatial hs isOpen_univ hf)
  have he (y : X) := (Wave.interval_bounds hs.le (fun t => f (t,y))).2.1
  rw [← funext he]
  exact contDiffOn_univ.mp hh.1

private theorem integral_fderiv {f : PlaneEvent → ℝ} (hs : 0 < s)
    (hf : ContDiffOn ℝ ∞ f (Planar.strip s)) (x v : X) :
    fderiv ℝ (fun y => ∫ t in Icc 0 s, f (t,y)) x v =
      ∫ t in Icc 0 s, fderiv ℝ (fun y => f (t,y)) x v := by
  let D (y : X) (t : ℝ) := fderiv ℝ (fun z => f (t,z)) y
  have h := Calculus.ClosedFlow.slab_spatial hs isOpen_univ hf
  have he : MapsTo Prod.swap (univ ×ˢ Icc (0:ℝ) s) (Planar.strip s) :=
    fun z hz => ⟨hz.2,hz.1⟩
  have hc : ContinuousOn (Function.uncurry D) (univ ×ˢ Icc 0 s) :=
    (h.continuous_deriv le_top).comp continuous_swap.continuousOn he
  have hd := HarmonicBackground.interval_parameter (F := fun y t => f (t,y)) (D := D)
    isOpen_univ (mem_univ x) hs.le (h.cont.comp continuous_swap.continuousOn he)
    (fun y hy t ht => h.hasFDerivAt le_top (t,y) ⟨ht,hy⟩) hc
  have hi := (HarmonicBackground.section_continuous hc (mem_univ x)).intervalIntegrable_of_Icc
    (μ := volume) hs.le
  have hf' (y : X) := (Wave.interval_bounds hs.le (fun t => f (t,y))).2.1
  rw [← funext hf',hd.fderiv,ContinuousLinearMap.intervalIntegral_apply hi]
  exact (Wave.interval_bounds hs.le (fun t => D x t v)).2.1

theorem integrand_smooth (hθ : ContDiff ℝ ∞ θ) (hF : ContDiffOn ℝ ∞ F (Planar.strip s)) :
    ContDiffOn ℝ ∞ (fun z : PlaneEvent => A.setting.n z * ‖θ z.2 • F z‖ ^ 2) (Planar.strip s) :=
  A.setting.n_smooth.mul (((hθ.comp_contDiffOn contDiffOn_snd).smul hF).norm_sq ℝ)

theorem terminal_smooth (hθ : ContDiff ℝ ∞ θ) (hF : ContDiffOn ℝ ∞ F (Planar.strip s)) :
    ContDiff ℝ ∞ (terminal A θ F) :=
  integral_smooth A.duration (integrand_smooth A hθ hF)

theorem terminal_fderiv (hθ : ContDiff ℝ ∞ θ) (hF : ContDiffOn ℝ ∞ F (Planar.strip s))
    (x : X) (a : Fin 2) :
    fderiv ℝ (terminal A θ F) x (axis a) =
      ∫ t in Icc 0 s, fderiv ℝ (fun y => A.setting.n (t,y) * ‖θ y • F (t,y)‖ ^ 2) x (axis a) :=
  integral_fderiv A.duration (integrand_smooth A hθ hF) x (axis a)

end Curvature.Optical.Bootstrap.WeakRay
