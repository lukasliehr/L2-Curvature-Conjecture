import Curvature.Fourier.TimeSlices.Trace.Limit

/-!
# Continuity of the half-order trace

For `st:initial-dyadic:trace`, suppose the squared truncated Fourier
norms have a common modulus of continuity. Pass to the supremum and
use the parallelogram law with a single truncation of the sum of two
slices. This gives strong continuity, including at the two caps.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Initial.ProductTrace
open Sobolev (L2Class Hs weight)
open Fourier.TimeSlices.Trace (form trunc_limit)

attribute [local instance 50] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "P" => Hs.physical (d := 2) (E := E) (by norm_num : (0:ℝ) ≤ 1/2)

theorem half_sup (u : Hs (1/2) 2 E) :
    ENNReal.ofReal (‖u‖^2) = ⨆ m, ENNReal.ofReal (form m (P u) (P u)) := by
  have he : (fun ξ => weight ξ ^ (1/2:ℝ) • (𝓕 (P u) : L2Class 2 E) ξ) =ᵐ[volume] u.stored := by
    filter_upwards [Hs.fourier_physical (by norm_num : (0:ℝ) ≤ 1/2) u] with ξ hξ
    rw [hξ,u.recover]
  rw [← trunc_limit,eLpNorm_congr_ae he,← Lp.enorm_def,← ofReal_norm,
    ENNReal.ofReal_pow (norm_nonneg _)]
  rfl

theorem form_le (u : Hs (1/2) 2 E) (m : ℕ) :
    form m (P u) (P u) ≤ ‖u‖^2 := by
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [half_sup]
  exact le_iSup (fun k => ENNReal.ofReal (form k (P u) (P u))) m

theorem half_le (u : Hs (1/2) 2 E) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ m, form m (P u) (P u) ≤ c) : ‖u‖^2 ≤ c := by
  apply (ENNReal.ofReal_le_ofReal_iff hc).mp
  rw [half_sup]
  exact iSup_le fun m => ENNReal.ofReal_le_ofReal (hu m)

theorem approximate (u : Hs (1/2) 2 E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m, ‖u‖^2 - δ < form m (P u) (P u) := by
  by_contra! h
  have hc : 0 ≤ ‖u‖^2 - δ := by
    refine le_trans ?_ (h 0)
    rw [Fourier.TimeSlices.Trace.diagonal]
    exact integral_nonneg fun ξ =>
      mul_nonneg (Fourier.TimeSlices.Trace.trunc_nonneg ..) (sq_nonneg _)
  linarith [half_le u hc h]

private theorem continuous_test {a b s : ℝ} {v : ℝ → L2Class 2 E}
    (hv : ContinuousWithinAt v (Icc a b) s) (m : ℕ) :
    ContinuousWithinAt (fun t => form m (v t + v s) (v t + v s)) (Icc a b) s := by
  have hu : ContinuousWithinAt (fun t => v t + v s) (Icc a b) s :=
    hv.add continuousWithinAt_const
  exact ((form m).continuous.continuousAt.comp_continuousWithinAt hu).clm_apply hu

theorem half_continuous {a b : ℝ} (z : ℝ → Hs (1/2) 2 E)
    (hv : ContinuousOn (fun t => P (z t)) (Icc a b))
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc a b))
    (hinc : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ m,
      form m (P (z t)) (P (z t)) - form m (P (z s)) (P (z s)) ≤ |F t - F s|) :
    ContinuousOn z (Icc a b) := by
  intro s hs
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨m,hm⟩ := approximate (z s + z s) (show 0 < ε^2 by positivity)
  rw [map_add,← two_smul ℝ (z s),norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hm
  let G (t : ℝ) := 4 * ‖z s‖^2 + 2 * |F t - F s| -
    form m (P (z t) + P (z s)) (P (z t) + P (z s))
  have hg : ContinuousWithinAt G (Icc a b) s := by
    have h₁ : ContinuousWithinAt (fun t => 4 * ‖z s‖^2 + 2 * |F t - F s|) (Icc a b) s :=
      continuousWithinAt_const.add
        (continuousWithinAt_const.mul ((hF s hs).sub continuousWithinAt_const).abs)
    exact h₁.sub (continuous_test (hv s hs) m)
  have hh : G s < ε^2 := by
    unfold G
    rw [sub_self,abs_zero]
    nlinarith
  filter_upwards [self_mem_nhdsWithin, hg.eventually (gt_mem_nhds hh)] with t ht he
  have hu : ‖z t‖^2 ≤ ‖z s‖^2 + |F t - F s| := by
    refine half_le _ (by positivity) fun k => ?_
    linarith [hinc t ht s hs k,form_le (z s) k]
  have hl := form_le (z t + z s) m
  rw [map_add] at hl
  change G t < ε^2 at he
  unfold G at he
  rw [dist_eq_norm]
  nlinarith [parallelogram_law_with_norm ℂ (z t) (z s)]

end Curvature.Initial.ProductTrace
