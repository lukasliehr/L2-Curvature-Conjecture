import Curvature.Initial.Planar.Decay
import Curvature.Sobolev.CoordinateSobolev
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The two half-line bounds for a square on the plane

For Lemma 47.1 (`st:PI-calculus:GN`), integrate towards both
ends. The two boundary terms vanish by integrability of the
square and its derivative on each individual line.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.Planar
open Parabolic.Graph (Plane)
open Sobolev (axis)
open Sobolev.Grid (plane volume_plane)
open GraphTail (tail)
variable {f u v : Plane → ℝ}

theorem line_bound {a b d : ℝ → ℝ} (ha : Integrable a) (hb : Integrable b)
    (hd : Continuous d) (he : ∀ s, HasDerivAt a (d s) s)
    (hle : ∀ s, |d s| ≤ 2 * b s) (x : ℝ) : a x ≤ ∫ s, b s := by
  have hi := hb.const_mul (2:ℝ)
  have hdi : Integrable d := hi.mono' hd.aestronglyMeasurable
    (.of_forall fun s => (Real.norm_eq_abs _).trans_le (hle s))
  have hl := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := x)
    (fun s _ => he s) hdi.integrableOn ha.integrableOn
  have hu := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := x)
    (fun s _ => he s) hdi.integrableOn ha.integrableOn
  have h₁ := integral_Iic_of_hasDerivAt_of_tendsto' (a := x)
    (fun s _ => he s) hdi.integrableOn hl
  have h₂ := integral_Ioi_of_hasDerivAt_of_tendsto' (a := x)
    (fun s _ => he s) hdi.integrableOn hu
  have h₃ : (∫ s in Iic x, d s) ≤ ∫ s in Iic x, 2*b s :=
    integral_mono hdi.integrableOn hi.integrableOn (fun s => (le_abs_self _).trans (hle s))
  have h₄ : (∫ s in Ioi x, -d s) ≤ ∫ s in Ioi x, 2*b s :=
    integral_mono hdi.neg.integrableOn hi.integrableOn
      (fun s => (neg_le_abs _).trans (hle s))
  have hs := add_le_add h₃ h₄
  rw [h₁,integral_neg,h₂,← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    hi.integrableOn hi.integrableOn,Iic_union_Ioi,setIntegral_univ,integral_const_mul] at hs
  linarith

theorem plane_first (x y : ℝ) : plane (x,y) 0 = x :=
  prependTime_first _ _

theorem plane_last (x y : ℝ) : plane (x,y) 1 = y := by
  let L := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  exact (concat_natAdd (L x) (L y) 0).trans (OrthonormalBasis.singleton_repr _ _)

theorem axes : plane (1,0) = axis 0 ∧ plane (0,1) = axis 1 := by
  constructor <;> ext i <;> fin_cases i <;> simp [plane_first,plane_last,axis]

theorem Fast.line (hf : Fast f) {l : ℝ → Plane} (hc : Continuous l)
    (hl : ∀ t, ‖t‖ ≤ ‖l t‖) : Integrable (fun t => f (l t)) := by
  obtain ⟨C,hC,h⟩ := hf.decay
  have hi : Integrable (fun t : ℝ => (1 + ‖t‖^2) ^ (-(4:ℝ)/2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by simp)
  apply (hi.const_mul C).mono' (hf.continuous.comp hc).aestronglyMeasurable
  refine .of_forall fun t => (Real.norm_eq_abs _).trans_le ((h _).trans ?_)
  rw [tail,Parabolic.Continuation.Weight.power_eq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (hl t) 2) _) (by norm_num)) hC

theorem on_line (hu : Fast u) (hv : Fast v) (hs : ContDiff ℝ 1 u)
    {i : Fin 2} (hb : ∀ y, |D i u y| ≤ 2 * v y)
    {l : ℝ → Plane} (hl : ∀ t, ‖t‖ ≤ ‖l t‖) (hd : ∀ t, HasDerivAt l (axis i) t)
    (x : ℝ) : u (l x) ≤ ∫ t, v (l t) := by
  have hc : Continuous l := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  refine line_bound (hu.line hc hl) (hv.line hc hl)
    (((hs.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis i))).comp hc)
    (fun t => ?_) (fun t => hb (l t)) x
  exact ((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hd t))

theorem along_first (hu : Fast u) (hv : Fast v) (hs : ContDiff ℝ 1 u)
    (hb : ∀ y, |D 0 u y| ≤ 2 * v y) (x y : ℝ) :
    u (plane (x,y)) ≤ ∫ t, v (plane (t,y)) := by
  apply on_line hu hv hs hb (l := fun t => plane (t,y)) _ _ x
  · intro t
    simpa only [plane_first] using PiLp.norm_apply_le (plane (t,y)) 0
  intro t
  rw [← axes.1]
  exact plane.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

theorem along_last (hu : Fast u) (hv : Fast v) (hs : ContDiff ℝ 1 u)
    (hb : ∀ y, |D 1 u y| ≤ 2 * v y) (x y : ℝ) :
    u (plane (x,y)) ≤ ∫ t, v (plane (x,t)) := by
  apply on_line hu hv hs hb (l := fun t => plane (x,t)) _ _ y
  · intro t
    simpa only [plane_last] using PiLp.norm_apply_le (plane (x,t)) 1
  intro t
  rw [← axes.2]
  exact plane.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))

end Curvature.Initial.Planar
