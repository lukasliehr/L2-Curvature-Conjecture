import Curvature.Analysis.CompactParameter
import Curvature.Hilbert.Limits

/-!
# Time increments and their one-sided derivatives

The first integral uses just the interior derivative of the path.
For the converse apply continuity relative to the given interval,
which need not be compact, bounded or open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology
noncomputable section

namespace Curvature.ClassicalLapse.Increments
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {J : Set ℝ} {F H : ℝ → E} {s t : ℝ}

theorem integral (hJ : OrdConnected J) (hF : ContinuousOn F J) (hH : ContinuousOn H J)
    (hd : ∀ u ∈ interior J, HasDerivAt F (H u) u) (hs : s ∈ J) (ht : t ∈ J) :
    F t - F s = ∫ u in s..t, H u := by
  have he {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :=
    Hilbert.segment_increments hab (hF.mono (hJ.out ha hb)) (hH.mono (hJ.out ha hb))
      (fun u hu => hd u (interior_maximal (Ioo_subset_Icc_self.trans (hJ.out ha hb)) isOpen_Ioo hu))
  rcases le_total s t with h|h
  · exact (he hs ht h).1
  · exact (he ht hs h).2.1

theorem derivative (hJ : OrdConnected J) (hH : ContinuousOn H J) (ht : t ∈ J)
    (he : ∀ u ∈ J, F u - F t = ∫ s in t..u, H s) :
    HasDerivWithinAt F (H t) J t := by
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hsmall⟩ := Metric.continuousWithinAt_iff.mp (hH t ht) ε hε
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hr)] with u hu hur
  have hseg := hJ.uIcc_subset ht hu
  have hball := (convex_ball t r).ordConnected.uIcc_subset (mem_ball_self hr) hur
  have hi : IntervalIntegrable H volume t u := (hH.mono hseg).intervalIntegrable
  change ‖F u - F t - (u-t) • H t‖ ≤ ε * ‖u-t‖
  rw [he _ hu,← intervalIntegral.integral_const,← intervalIntegral.integral_sub hi
    intervalIntegrable_const,Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
    have hh := uIoc_subset_uIcc hx
    simpa only [dist_eq_norm] using (hsmall (hseg hh) (hball hh)).le

end Curvature.ClassicalLapse.Increments
