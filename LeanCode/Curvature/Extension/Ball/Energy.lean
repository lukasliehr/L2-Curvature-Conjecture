import Curvature.Extension.Ball.Collar
import Curvature.Measure.Mollifier.Weak
import Curvature.Measure.PolarCollar

/-!
# Sobolev energy on one exterior collar

The integral of the squared Cartesian jet length is exactly the square
of the unweighted Sobolev norm. The polar change of variables applies to
that nonnegative Borel function and gives the factor 4/B before taking
square roots.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Ball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : X → E} {δ B L : ℝ} {x : X}

theorem unit_ball_coe : (Weighted.ball 1 : Set X) = ball 0 1 := by
  ext x
  change ‖x‖ < 1 ↔ x ∈ ball (0 : X) 1
  simp [mem_ball]

theorem volume_inside : Weighted.vol (Weighted.ball 1) = volume.restrict (ball (0 : X) 1) := by
  rw [Weighted.vol, unit_ball_coe]

theorem volume_split : Weighted.vol ⊤ =
    Weighted.vol (Weighted.ball 1) + Weighted.vol (Weighted.exterior 1) := by
  have he : ((Weighted.ball 1 : Set X)ᶜ) =ᵐ[volume] (Weighted.exterior 1 : Set X) := by
    have h : ∀ᵐ x : X ∂volume, ‖x‖ ≠ 1 := by
      rw [ae_iff]
      exact measure_mono_null (fun x hx => by
        simpa [mem_sphere] using not_not.mp hx) unit_sphere_null
    filter_upwards [h] with x hx
    apply propext
    change ¬ ‖x‖ < 1 ↔ 1 < ‖x‖
    exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h) hx.symm, not_lt.mpr ∘ le_of_lt⟩
  change volume.restrict (univ : Set X) = _ + volume.restrict (Weighted.exterior 1 : Set X)
  rw [Measure.restrict_univ, ← Measure.restrict_congr_set he,
    Weighted.vol]
  exact (Measure.restrict_add_restrict_compl (Weighted.ball 1).isOpen.measurableSet).symm

theorem jetLength_continuous (m : ℕ) (hg : ContDiff ℝ ∞ g) :
    Continuous (jetLength m g) :=
  (continuous_finsetSum _ (fun _ _ =>
    ((Sobolev.directional_contDiff hg _).continuous.norm.pow 2))).sqrt

theorem jetLength_sq (m : ℕ) (g : X → E) (x : X) :
    ENNReal.ofReal (jetLength m g x) ^ 2 =
      ∑ α : Weighted.JetIndex m, ‖Sobolev.directional
        (Sobolev.coordinateDirections α.val) g x‖ₑ ^ 2 := by
  rw [← ENNReal.ofReal_pow (jetLength_nonneg m g x), jetLength,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun _ _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem jetLength_integral [CompleteSpace E] (Ω : Weighted.Region) (m : ℕ)
    (hg : ContDiff ℝ ∞ g) :
    (∫⁻ y, ENNReal.ofReal (jetLength m g y) ^ 2 ∂Weighted.vol Ω) =
      HmNorm Ω m g ^ 2 := by
  simp only [jetLength_sq]
  rw [lintegral_finsetSum, HmNorm, Weighted.unweightedNorm_sq, Weighted.unweightedSq]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [eLpNorm_congr_ae (classical_partial (Ω := Ω) hg.contDiffOn α.val),
      Weighted.eLpNorm_two_sq]
  · exact fun _ _ => (Sobolev.directional_contDiff hg _).continuous.enorm.measurable.pow_const _

theorem en_le_of_sq_le {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_two] at h
  have h' := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ (2 : ℝ)⁻¹)
  rwa [ENNReal.rpow_rpow_inv two_ne_zero, ENNReal.rpow_rpow_inv two_ne_zero] at h'

theorem collarTerm_deriv_zero (hd : 0 < δ) (hB : 1 ≤ B) (g : X → E)
    (i : ℕ) (hx : 1 + δ / B < ‖x‖) :
    iteratedFDeriv ℝ i (collarTerm δ B g) x = 0 := by
  have he : collarTerm δ B g =ᶠ[𝓝 x] (0 : X → E) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    have h : δ / B < ‖y‖ - 1 := by linarith [show 1 + δ / B < ‖y‖ from hy]
    have h' := (div_lt_iff₀ (zero_lt_one.trans_le hB)).mp h
    rw [collarTerm_eq, neg_mul, mul_comm B, profile_zero hd g _ (neg_le_neg h'.le)]
    rfl
  exact ((he.iteratedFDeriv ℝ i).eq_of_nhds).trans (by simp)

theorem collarTerm_energy [CompleteSpace E] (hd : 0 < δ) (hd' : δ < 1 / 4) (hB : 1 ≤ B)
    (hL : 0 ≤ L) (hg : ContDiff ℝ ∞ g) (m i : ℕ)
    (hb : ∀ x ∈ annulus, ‖iteratedFDeriv ℝ i (collarTerm δ B g) x‖ ≤ L * B ^ m *
      jetLength m g ((1 - B * (‖x‖ - 1)) • direction x)) :
    eLpNorm (iteratedFDeriv ℝ i (collarTerm δ B g)) 2 (Weighted.vol (Weighted.exterior 1)) ^ 2 ≤
      ENNReal.ofReal (L * B ^ m) ^ 2 *
        (ENNReal.ofReal (4 / B) * HmNorm (Weighted.ball 1) m g ^ 2) := by
  let A := {x : X | 1 < ‖x‖ ∧ ‖x‖ < 1 + δ / B}
  let J := fun y => ENNReal.ofReal (jetLength m g y) ^ 2
  let G := fun x => J ((1 - B * (‖x‖ - 1)) • direction x)
  let c := ENNReal.ofReal (L * B ^ m)
  have hc : c ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hA : MeasurableSet A := (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hA' : A ⊆ (Weighted.exterior 1 : Set X) := fun _ h => h.1
  have hJ : Measurable J := (jetLength_continuous m hg).measurable.ennreal_ofReal.pow_const _
  have hs : ∀ᵐ x : X ∂volume, ‖x‖ ≠ 1 + δ / B := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx => by simpa [mem_sphere] using not_not.mp hx)
      (Measure.addHaar_sphere _ (0 : X) (1 + δ / B))
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hL' := mul_nonneg hL (pow_nonneg hB₀.le m)
  rw [Weighted.eLpNorm_two_sq]
  calc
    _ ≤ ∫⁻ x, c ^ 2 * A.indicator G x ∂Weighted.vol (Weighted.exterior 1) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (Weighted.exterior 1).isOpen.measurableSet,
        ae_restrict_of_ae hs] with x hx hs'
      rcases lt_or_gt_of_ne hs' with hx'|hx'
      · have hm : x ∈ A := ⟨hx,hx'⟩
        have ha : x ∈ annulus :=
          ⟨hm.1.le, by linarith [div_le_self hd.le hB]⟩
        rw [indicator_of_mem hm, ← mul_pow, ← ofReal_norm]
        apply ENNReal.pow_le_pow_left
        rw [← ENNReal.ofReal_mul hL']
        exact ENNReal.ofReal_le_ofReal (hb x ha)
      · rw [collarTerm_deriv_zero hd hB g i hx']
        simp
    _ = c ^ 2 * ∫⁻ x in A, G x := by
      rw [lintegral_const_mul' _ _ hc, lintegral_indicator hA, Weighted.vol,
        Measure.restrict_restrict_of_subset hA']
    _ ≤ _ := by
      rw [← jetLength_integral (Weighted.ball 1) m hg, volume_inside]
      exact mul_le_mul_right (collar_lintegral_le hd hd' hB hJ) _

end Curvature.Extension.Ball
