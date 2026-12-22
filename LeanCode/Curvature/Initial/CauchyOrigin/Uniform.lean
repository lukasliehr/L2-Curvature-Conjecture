import Curvature.Initial.CauchyOrigin.Approximation
import Curvature.Initial.CauchyOrigin.Smooth

/-!
# Uniform convergence on compact spatial sets

At each sign and in both rows the discarded part is dominated
by an L¹ tail times a single bound on the amplitude on that set.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CauchyOrigin
open Angular (Sphere Space)
open CauchyRows (X X₂ scale rep annular annular₂)
open FIO.Spectral (Energy)
open Inversion (Inputs Seed Sign Amplitude)
open Parabolic.Graph (Field)
open Optical.NormalData (plus minus)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Differentiate (T integrand radial normalization unit)

variable {v : Seed} {b : Amplitude} {h : Space → ℂ}
    {K : Set Space}

theorem integrand_indicator (v : Seed) (b : Amplitude) (h : Space → ℂ) (s : Set Space)
    (x : Space) :
    integrand v b (s.indicator h) x = s.indicator (integrand v b h x) := by
  funext ξ
  by_cases hx : ξ ∈ s
  · rw [indicator_of_mem hx,integrand,integrand,indicator_of_mem hx]
  rw [indicator_of_notMem hx,integrand,indicator_of_notMem hx,mul_zero,ite_self]

theorem subtract (hv : Measurable v) (hb : Continuous b) (hm : Measurable h)
    (hh : Integrable h volume) (n : ℕ) (x : Space) :
    T v b h x - T v b (cut n h) x =
      normalization • ∫ ξ, integrand v b ((removed n).indicator h) x ξ := by
  have hi := integrable hv hb hm hh x
  rw [T,T,cut,integrand_indicator,integrand_indicator,← smul_sub,
    ← integral_sub hi (hi.indicator (removed_measurable n).compl)]
  refine congrArg (normalization • ·) (integral_congr_ae (.of_forall fun ξ => ?_))
  by_cases hx : ξ ∈ removed n <;> simp [hx]

theorem uniform (hv : Measurable v) (hb : Continuous b) (hm : Measurable h)
    (hh : Integrable h volume) (hk : IsCompact K) :
    TendstoUniformlyOn (fun n => T v b (cut n h)) (T v b h) atTop K := by
  have hu : IsCompact (K ×ˢ (univ : Set Sphere)) := hk.prod isCompact_univ
  obtain ⟨B,hB⟩ := hu.exists_bound_of_continuousOn hb.continuousOn
  let C := max B 0
  have hc : 0 ≤ C := le_max_right ..
  have ht := (DominatedNorm.tails (l := atTop) le_rfl (by simp)
    (memLp_one_iff_integrable.mpr hh) removed_measurable removed_eventually).2.2
  have ht' := ht.const_mul (‖normalization‖ * C)
  rw [mul_zero] at ht'
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ht'.eventually (gt_mem_nhds hε)] with n hn x hx
  let k := (removed n).indicator h
  have hi := hh.indicator (removed_measurable n)
  have he (ξ : Space) : ‖integrand v b k x ξ‖ ≤ C * ‖k ξ‖ := by
    by_cases hz : ξ = 0
    · rw [integrand,if_pos hz,norm_zero]
      exact mul_nonneg hc (norm_nonneg _)
    rw [integrand,if_neg hz,norm_mul,norm_mul,mul_assoc Complex.I,← Complex.ofReal_mul,
      Complex.norm_exp_I_mul_ofReal,one_mul]
    exact mul_le_mul_of_nonneg_right ((hB (x,unit ξ) ⟨hx,trivial⟩).trans
      (le_max_left ..)) (norm_nonneg _)
  rw [dist_eq_norm,subtract hv hb hm hh,norm_smul]
  refine lt_of_le_of_lt ?_ hn
  rw [lpNorm_one_eq_integral_norm hi.1,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.norm.const_mul C) (.of_forall he)

theorem radial_cut (n : ℕ) (h : Space → ℂ) : radial (cut n h) = cut n (radial h) := by
  funext ξ
  by_cases hx : ξ ∈ removed n <;> simp [radial,cut,hx]

end Curvature.Initial.CauchyOrigin
