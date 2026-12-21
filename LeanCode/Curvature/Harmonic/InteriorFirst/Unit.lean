import Curvature.Harmonic.InteriorFirst.Matrix
import Curvature.Harmonic.InteriorFirst.Dilation

/-!
# Interpolation and the endpoint estimate on the fixed ball

The Hessian in the chart definition is already the full ordered
array. After rescaling, apply local interpolation to the deviation
from the identity. The endpoint representative agrees with this
smooth deviation throughout the smaller ball.

See `st:harmonic-a:interior-first`.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic

open Atlas Sobolev Extension.Ball.Density
open RicciCoordinates (Mat)
open Sobolev.Ball (region)
open FixedChart (MetricField measure)

local notation "I" => 𝓘(ℝ, X)

namespace InteriorFirst

def constant : ℝ := 3 * localConstant (1/2) * (1 + endpointConstant (1/2))

theorem constant_pos : 0 < constant :=
  mul_pos (mul_pos (by norm_num) (localConstant_pos (by norm_num)))
    (add_pos one_pos (endpointConstant_pos (by norm_num)))

variable {ε : ℝ} {f : MetricField} {x y : X}

theorem holder_from_seminorm {s : Set X} {D : ℝ} (hd : 0 ≤ D)
    (h : Morrey.seminorm s (1/2) f ≤ ENNReal.ofReal D) (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ D * √‖x-y‖ := by
  by_cases he : x = y
  · simp [he]
  have h₀ : 0 < ‖x-y‖ ^ (1/2:ℝ) := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr he) _
  have hh : ‖f x - f y‖ₑ / ENNReal.ofReal (‖x-y‖ ^ (1/2:ℝ)) ≤ ENNReal.ofReal D :=
    (le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup (fun _ : x ≠ y => ‖f x - f y‖ₑ / ENNReal.ofReal (‖x-y‖ ^ (1/2:ℝ))) he))).trans h
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr h₀).ne' ENNReal.ofReal_ne_top,
    ← ofReal_norm,← ENNReal.ofReal_mul hd,ENNReal.ofReal_le_ofReal_iff (mul_nonneg hd h₀.le)] at hh
  rwa [Real.sqrt_eq_rpow]

private theorem two_of_continuous {F : Type*} [NormedAddCommGroup F] {v : X → F}
    {r : ℝ} (hc : ContinuousOn v (ball 0 r)) (hb : eLpNorm v 2 (measure 0 r) < ⊤) :
    MemLp v 2 (measure 0 r) :=
  ⟨hc.aestronglyMeasurable measurableSet_ball,hb⟩

theorem unit_estimate (hε : 0 < ε) (hs : ContDiffOn ℝ ∞ f (ball 0 (9/10)))
    (hb : ∀ y ∈ ball 0 (9/10), ‖f y‖ ≤ 2*ε)
    (hd : eLpNorm (D₂ f) 2 (measure 0 (9/10)) ≤ ENNReal.ofReal ε) :
    eLpNorm f 2 (measure 0 (1/2)) + eLpNorm (D₁ f) 2 (measure 0 (1/2)) +
      eLpNorm (D₂ f) 2 (measure 0 (1/2)) + eLpNorm (D₁ f) 6 (measure 0 (1/4)) ≤
      ENNReal.ofReal (constant*ε) ∧
    ∀ x ∈ ball 0 (1/4), ∀ y ∈ ball 0 (1/4), ‖f x - f y‖ ≤ constant * ε * √‖x-y‖ := by
  letI := InteriorHessian.frobeniusInner 3
  have ha : ∀ᵐ y ∂measure 0 (9/10), ‖f y‖ ≤ 2*ε := (ae_restrict_mem measurableSet_ball).mono hb
  have hm := memLp_top_of_bound (hs.continuousOn.aestronglyMeasurable measurableSet_ball) _ ha
  have hc : ContinuousOn (D₂ f) (ball 0 (9/10)) :=
    fun y hy => (continuousAt_D₂ (hs.contDiffAt (isOpen_ball.mem_nhds hy))).continuousWithinAt
  have ht : MemLp (D₂ f) 2 (measure 0 (9/10)) :=
    two_of_continuous hc (hd.trans_lt ENNReal.ofReal_lt_top)
  have hr : (0:ℝ) < 1/2 := by norm_num
  have h₁ := localConstant_pos hr
  have h₂ := endpointConstant_pos hr
  obtain ⟨hw,hh⟩ := local_interpolation hr (by norm_num) hs hm ht (FixedChart.weak_hessian hs)
  let N := orderedSize (region 0 (1/2)) 2 2 f (D₁ f) (D₂ f)
  have hn : N ≤ ENNReal.ofReal (3 * localConstant (1/2) * ε) := by
    refine (ENNReal.le_ofReal_iff_toReal_le hw.finite.ne (by positivity)).mpr (hh.trans ?_)
    rw [show 3 * localConstant (1/2) * ε = localConstant (1/2) * (2*ε+ε) by ring]
    apply mul_le_mul_of_nonneg_left _ h₁.le
    refine add_le_add ?_ (ENNReal.toReal_le_of_le_ofReal hε.le hd)
    rw [eLpNorm_exponent_top]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (eLpNormEssSup_le_of_ae_bound ha)
  have h₃ : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨v,_,_,hu,he⟩ := local_continuity h₃ (by norm_num) hw
  have hev := hu f (hs.continuousOn.mono (ball_subset_ball (by norm_num))) EventuallyEq.rfl
  have he' : N + (ENNReal.ofReal (endpointConstant (1/2)) * N) ≤ ENNReal.ofReal (constant*ε) := by
    refine (add_le_add hn (mul_le_mul_right hn _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul h₂.le,← ENNReal.ofReal_add (by positivity) (by positivity)]
    unfold constant
    congr 1
    ring
  refine ⟨?_,fun x hx y hy => ?_⟩
  · refine (add_le_add le_rfl ((le_add_right (le_add_left le_rfl)).trans he)).trans ?_
    simpa only [N,orderedSize,if_pos (by decide : 1 ≤ 2),if_pos le_rfl] using! he'
  · rw [hev hx,hev hy]
    exact holder_from_seminorm (mul_pos constant_pos hε).le
      ((le_add_left le_rfl).trans (he.trans ((le_add_left le_rfl).trans he'))) hx hy

end InteriorFirst
end Curvature.Harmonic
