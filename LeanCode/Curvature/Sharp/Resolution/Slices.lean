import Curvature.Sharp.Setting.Mixed

/-!
# Integrable slices and mixed L² slices on the slab

Definition 23.6(4). The L¹ slice map can be measured directly
using distances to fixed L¹ classes and separability. This avoids
choosing a sequence of spatial truncations. Both assignments
respect null sets for the product measure.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

open TopologicalSpace
open Fourier.ProductL2 (slice slice_of_ae)

variable {E : Type*} [NormedAddCommGroup E] {u v : ℝ × X → E}
    {T : ℝ} {q : ℝ≥0∞}

open scoped Classical in
def sliceOne (u : ℝ × X → E) (t : ℝ) : Lp E 1 (volume : Measure X) :=
  if h : MemLp (fun x => u (t,x)) 1 volume then h.toLp _ else 0

theorem sliceOne_ae {t : ℝ} (h : MemLp (fun x => u (t,x)) 1 volume) :
    ⇑(sliceOne u t) =ᵐ[volume] fun x => u (t,x) := by
  rw [sliceOne,dif_pos h]
  exact h.coeFn_toLp

private theorem sliceOne_distance (hu : StronglyMeasurable u)
    (b : Lp E 1 (volume : Measure X)) : Measurable fun t => dist (sliceOne u t) b := by
  classical
  let g (z : ℝ × X) := u z - b z.2
  have hg : StronglyMeasurable g :=
    hu.sub ((Lp.stronglyMeasurable b).comp_measurable measurable_snd)
  let A := {t | MemLp (fun x => u (t,x)) 1 volume}
  have hm : MeasurableSet A := by
    have hs (t : ℝ) : AEStronglyMeasurable (fun x => u (t,x)) volume :=
      (hu.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    simp only [A,MemLp,hs,true_and]
    exact measurableSet_lt (measurable_tx hu 1) measurable_const
  have he : (fun t => dist (sliceOne u t) b) =
      fun t => if t ∈ A then (eLpNorm (fun x => g (t,x)) 1 volume).toReal else dist 0 b := by
    funext t
    by_cases h : t ∈ A
    · rw [if_pos h,Lp.dist_edist,Lp.edist_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((sliceOne_ae h).sub EventuallyEq.rfl))
    · rw [if_neg h,sliceOne]
      exact congrArg (dist · b) (dif_neg (show ¬ MemLp (fun x => u (t,x)) 1 volume from h))
  rw [he]
  exact Measurable.ite hm (measurable_tx hg 1).ennreal_toReal measurable_const

variable [SeparableSpace E]

theorem sliceOne_measurable (hu : StronglyMeasurable u) : StronglyMeasurable (sliceOne u) := by
  letI : Fact ((1:ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  exact Fourier.ProductL2.stronglyMeasurable_of_dist _ (sliceOne_distance hu)

theorem sliceOne_integrable (hu : Integrable u (slab T)) :
    MemLp (sliceOne u) 1 (time T) ∧ eLpNorm (sliceOne u) 1 (time T) = eLpNorm u 1 (slab T) ∧
    ∀ᵐ t ∂time T, ⇑(sliceOne u t) =ᵐ[volume] fun x => u (t,x) := by
  have hv := hu.aestronglyMeasurable
  have hae : ∀ᵐ t ∂time T, MemLp (fun x => u (t,x)) 1 volume :=
    hu.prod_right_ae.mono fun _ h => memLp_one_iff_integrable.mpr h
  have hm : AEStronglyMeasurable (sliceOne u) (time T) := by
    refine (sliceOne_measurable hv.stronglyMeasurable_mk).aestronglyMeasurable.congr ?_
    filter_upwards [hae,Measure.ae_ae_eq_curry_of_prod hv.ae_eq_mk] with t ht he
    exact Lp.ext ((sliceOne_ae (ht.ae_eq he)).trans (he.symm.trans (sliceOne_ae ht).symm))
  have he : eLpNorm (sliceOne u) 1 (time T) = eLpNorm u 1 (slab T) := by
    rw [eLpNorm_one_eq_lintegral_enorm,eLpNorm_one_eq_lintegral_enorm,slab,
      lintegral_prod _ hv.enorm]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with t ht
    rw [← eLpNorm_one_eq_lintegral_enorm,← eLpNorm_congr_ae (sliceOne_ae ht),Lp.enorm_def]
  exact ⟨⟨hm,he.trans_lt (memLp_one_iff_integrable.mpr hu).2⟩,he,
    hae.mono fun _ ht => sliceOne_ae ht⟩

theorem sliceTwo_integrable (hq : 1 ≤ q) (hu : AEStronglyMeasurable u (slab T))
    (hf : tx T q 2 u < ⊤) :
    MemLp (slice volume u) 1 (time T) ∧
    eLpNorm (slice volume u) 1 (time T) ≤
      ENNReal.ofReal T ^ (1-1/q.toReal) * tx T q 2 u ∧
    ∀ᵐ t ∂time T, ⇑(slice volume u t) =ᵐ[volume] fun x => u (t,x) := by
  have he := tx_congr q 2 hu.ae_eq_mk
  obtain ⟨hm,hn,ha⟩ := tx_two_slice hq hu.stronglyMeasurable_mk (he.symm.trans_lt hf)
  have hc : slice volume u =ᵐ[time T] slice volume (hu.mk u) := by
    filter_upwards [ha,Measure.ae_ae_eq_curry_of_prod hu.ae_eq_mk] with t ht ht'
    exact slice_of_ae (ht'.trans ht.2.symm)
  have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hm.1
  rw [time_mass,ENNReal.toReal_one,div_one,hn,← he,mul_comm,← eLpNorm_congr_ae hc] at hb
  refine ⟨(hm.mono_exponent hq).ae_eq hc.symm,hb,?_⟩
  filter_upwards [ha,Measure.ae_ae_eq_curry_of_prod hu.ae_eq_mk,hc] with t ht ht' ht''
  rw [ht'']
  exact ht.2.trans ht'.symm

end Curvature.Sharp
