import Curvature.Parabolic.Composition.Transfer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Recovering the Sobolev derivative by evaluation along a segment

For `sc:parabolic:composition`, the derivative is first identified
after each spatial evaluation. The continuity assumption is on the
operator field alone. Its integral recovers the increment by separation
of the continuous representatives.
-/

open Set Filter MeasureTheory Metric
open scoped Real ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Composition.Derivative
open Sobolev (Domain Hs)
open Sobolev.Product (H4 four_gt contraction contraction_apply contraction_le C244)
local notation "rep" => Hs.realRepresentative

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {f : E → H4 ℝ} {D : E → E →L[ℝ] H4 ℝ} {z v : E}

theorem increment (hc : ContinuousOn D U)
    (hd : ∀ w ∈ U, ∀ x : X, HasFDerivAt (fun u => rep (f u) x) ((eval x).comp (D w)) w)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, z + t • v ∈ U) :
    IntervalIntegrable (fun t : ℝ => D (z + t • v) v) volume 0 1 ∧
      f (z+v) - f z = ∫ t : ℝ in 0..1, D (z + t • v) v := by
  let γ (t : ℝ) := z + t • v
  have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hm : MapsTo γ (uIcc 0 1) U := by rw [uIcc_of_le zero_le_one]; exact hs
  have hh : ContinuousOn (fun t => D (γ t) v) (uIcc 0 1) :=
    (hc.comp hγ.continuousOn hm).clm_apply continuousOn_const
  have hi := hh.intervalIntegrable (μ := volume)
  refine ⟨hi,Composition.ext fun x => ?_⟩
  have hi' : IntervalIntegrable (fun t => eval x (D (γ t) v)) volume 0 1 :=
    ((eval x).continuous.comp_continuousOn hh).intervalIntegrable
  have he (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s => rep (f (γ s)) x) (eval x (D (γ t) v)) t := by
    have hg : HasDerivAt γ v t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const v).const_add z
    exact (hd _ (hm ht) x).comp_hasDerivAt t hg
  change eval x (f (z+v) - f z) = eval x (∫ t in (0:ℝ)..1, D (γ t) v)
  rw [map_sub,← (eval x).intervalIntegral_comp_comm hi,intervalIntegral.integral_eq_sub_of_hasDerivAt he hi']
  simp only [γ,one_smul,zero_smul,add_zero,eval_apply]

theorem of_increment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : E → F} {L : E → E →L[ℝ] F} (ho : IsOpen U) (hc : ContinuousOn L U)
    (hd : ∀ w v, (∀ t ∈ Icc (0:ℝ) 1, w + t • v ∈ U) →
      IntervalIntegrable (fun t : ℝ => L (w + t • v) v) volume 0 1 ∧
        g (w+v) - g w = ∫ t : ℝ in 0..1, L (w + t • v) v)
    (hz : z ∈ U) : HasFDerivAt g (L z) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have he : ∀ᶠ w in 𝓝 z, w ∈ U ∧ ‖L w - L z‖ < ε := by
    filter_upwards [ho.mem_nhds hz,
      (hc.continuousAt (ho.mem_nhds hz)).eventually (ball_mem_nhds (L z) hε)] with w hw h
    exact ⟨hw,by simpa only [mem_ball,dist_eq_norm] using h⟩
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [ball_mem_nhds (0:E) hr] with v hv
  have hline (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : z + t • v ∈ ball z r := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by simpa [mem_ball] using hv)
  obtain ⟨hi,hf⟩ := hd z v (fun t ht => (h (hline t ht)).1)
  have hc' : (∫ _t in (0:ℝ)..1, L z v) = L z v := by simp
  rw [hf,← hc',← intervalIntegral.integral_sub hi intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * ‖v‖) ?_).trans_eq (by simp)
  rw [uIoc_of_le zero_le_one]
  intro t ht
  exact (L (z+t • v) - L z).le_of_opNorm_le
    (h (hline t (Ioc_subset_Icc_self ht))).2.le v

theorem hasFDerivAt (ho : IsOpen U) (hc : ContinuousOn D U)
    (hd : ∀ w ∈ U, ∀ x : X, HasFDerivAt (fun u => rep (f u) x) ((eval x).comp (D w)) w)
    (hz : z ∈ U) : HasFDerivAt f (D z) z :=
  of_increment ho hc (fun _ _ => increment hc hd) hz

end Curvature.Parabolic.Composition.Derivative
