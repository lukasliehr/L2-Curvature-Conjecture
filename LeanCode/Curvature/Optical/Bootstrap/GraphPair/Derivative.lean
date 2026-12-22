import Curvature.Optical.Bootstrap.GraphPair.Forcing
import Curvature.Optical.Bootstrap.GraphPair.Increment
import Curvature.Optical.Bootstrap.GraphPair.Pairing
import Curvature.Optical.Bootstrap.GraphPair.Test
import Curvature.Optical.Bootstrap.GraphPair.Transpose

/-!
# Differentiating the first curvature potential

In `st:fd113-1:graph-pair` the pointwise equation first differentiates
the pairing on a compact test. The uniform bound for the density term
is multiplied by a residual which vanishes at the frozen input. The
opposite shift then controls the strong difference quotient in L².
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X Cutoff)
open Massive (W₁ block₁)
open Massive.Graph (Models)
open Sobolev (L2Class Hs)
open Heat (Profiles)
open Heat.Parameter (Time)
open Planar.Bands (extend extend_mem)

variable {C : Cutoff} {p : Profiles} {K₀ h η s L : ℝ} (A : SmallFace C p K₀ h η s)
    (M : ∀ t, Models block₁ (A.family.slice t) L)

local notation "X₂" => L2Class 2 W₁
local notation "V" => Hs 1 2 W₁

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open Sobolev.VectorDistribution (L1Loc)

def tested (t : Time s) (w : V) := pivot A t (residual A M t w)

def testedRate (t : Time s) (w φ : V) :=
  dual A M t (speed A M t w) φ + areaTerm A t (residual A M t w) φ

theorem tested_deriv {w φ : V} {u f : X → W₁}
    (hu : ContDiff ℝ ∞ u) (hw : ⇑(Hs.physical zero_le_one w) =ᵐ[volume] u)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hφ : ⇑(Hs.physical zero_le_one φ) =ᵐ[volume] f) (t : Time s) :
    HasDerivWithinAt (extend fun a => tested A M a w φ) (testedRate A M t w φ) (Icc 0 s) t := by
  let R := GraphSource.incoming A - coreShift A u
  let D := GraphSource.rate A - coreVariation A u
  have he (r : Time s) : ⇑(residual A M r w) =ᵐ[volume] fun x => R (r,x) :=
    (Lp.coeFn_sub _ _).trans ((lambdaPath_ae A r).sub (coreShift_ae A M hu hw r))
  have hd (r : Time s) (x : X) :
      HasDerivWithinAt (fun a => R (a,x)) (D (r,x)) (Icc 0 s) r := by
    have h := GraphSource.equation A r x
    rw [GraphSource.expression] at h
    exact h.sub (coreShift_time A hu r x)
  have hc : ContinuousOn R (Planar.strip s) :=
    (GraphSource.incoming_smooth A).continuousOn.sub (coreShift_smooth A hu).continuousOn
  have hv : ContinuousOn D (Planar.strip s) :=
    (GraphSource.rate_smooth A).continuousOn.sub (coreVariation_smooth A hu).continuousOn
  refine (pivot_deriv A hf hk hφ hc hv he hd t).congr_deriv ?_
  rw [testedRate,dual_test A M t _ _ (speed_weak A M t w) hf hk hφ]
  refine congrArg (· + areaTerm A t (residual A M t w) φ) (integral_congr_ae ?_)
  have ha := (L1Loc.repr_sub (rateField A t) (dualList (variation A M t w))).trans
    ((rateField_ae A t).sub ((dualList_ae _).trans (variation_ae A M hu hw t)))
  filter_upwards [ha] with x hx
  rw [hx]
  rfl

theorem tested_increment (t r : Time s) :
    tested A M r (U₁ A M t) =
      dual A M r (Hs.physical zero_le_one (U₁ A M r) - Hs.physical zero_le_one (U₁ A M t)) := by
  rw [tested,residual,← shift_U₁ A M r,map_sub,pivot_shift,pivot_shift,map_sub]

private theorem local_bound {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (T : Time s → E →L[ℝ] P →L[ℝ] ℂ) (v q : Time s → P → E)
    (B : Time s → E → P → ℂ) (K : ℝ)
    (hT : Continuous (fun z : Time s × E => T z.1 z.2))
    (hv : Continuous (fun z : Time s × P => v z.1 z.2))
    (hq : Continuous (fun z : Time s × P => q z.1 z.2))
    (hB : ∀ a x φ, ‖B a x φ‖ ≤ K * ‖x‖ * ‖φ‖)
    (t : Time s) (w : P) (hw : q t w = 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z : (Time s × P) × Time s in 𝓝 ((t,w),t), ∀ φ,
      ‖T z.1.1 (v z.1.1 z.1.2) φ + B z.1.1 (q z.1.1 z.1.2) φ -
        T z.2 (v t w) φ‖ ≤ ε * ‖φ‖ := by
  let d (z : (Time s × P) × Time s) := T z.1.1 (v z.1.1 z.1.2) - T z.2 (v t w)
  have hc : Continuous d :=
    (hT.comp' (continuous_fst.fst.prodMk (hv.comp' continuous_fst))).sub
      (hT.comp' (continuous_snd.prodMk (continuous_const (y := v t w))))
  have hz : d ((t,w),t) = 0 := sub_self _
  have hb : Continuous (fun z : (Time s × P) × Time s => ‖d z‖ + K * ‖q z.1.1 z.1.2‖) :=
    hc.norm.add ((hq.comp' continuous_fst).norm.const_mul K)
  have hh : ‖d ((t,w),t)‖ + K * ‖q t w‖ < ε := by
    rw [hz,hw,norm_zero,norm_zero,mul_zero,add_zero]
    exact hε
  filter_upwards [(hb.tendsto ((t,w),t)).eventually (gt_mem_nhds hh)] with z h
  intro φ
  rw [add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add ((d z).le_opNorm φ)
    (hB z.1.1 (q z.1.1 z.1.2) φ)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h.le (norm_nonneg _)

theorem tested_bound (hL : 1 ≤ L) (t : Time s) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z : (Time s × V) × Time s in 𝓝 ((t,U₁ A M t),t), ∀ φ,
      ‖testedRate A M z.1.1 z.1.2 φ - dual A M z.2 (speed A M t (U₁ A M t)) φ‖ ≤ ε * ‖φ‖ := by
  exact local_bound (dual A M) (speed A M) (residual A M) (areaTerm A) (areaCost K₀)
    (dual_joint A M) (speed_joint A M hL) (residual_joint A M) (area_bound A)
    t (U₁ A M t) (residual_self A M t) ε hε

theorem U₁_deriv (hL : 1 ≤ L) (t : Time s) :
    HasDerivWithinAt (extend fun a => Hs.physical zero_le_one (U₁ A M a))
      (speed A M t (U₁ A M t)) (Icc 0 s) t := by
  refine strong_derivative t _ _ (U₁ A M t) (dual A M) (tested A M) (testedRate A M)
    (Massive.Graph.physical_dense zero_le_one) (dual_lower A M) ?_ (tested_increment A M t)
    ?_ (tested_bound A M hL t)
  · intro r
    exact (pivot A r).continuous.comp (continuous_const.sub (shift A M r).continuous)
  rintro w ⟨u,hu,_,hw⟩ φ ⟨f,hf,hk,hφ⟩
  exact tested_deriv A M hu hw hf hk hφ

end Curvature.Optical.Bootstrap.GraphPair
