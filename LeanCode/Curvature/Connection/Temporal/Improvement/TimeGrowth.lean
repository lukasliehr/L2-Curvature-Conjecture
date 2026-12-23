import Curvature.ProductSlab.Sources.MixedRules
import Curvature.Sharp.Background.Measures
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Growth of a leaf norm in time

For Lemma `st:fd180-2:connection`. Along the time line of a point a smooth array `U` has the
derivative `n TU`. If `n ≤ 1` and the leaf measures do not depend on the time, then Minkowski's
inequality gives `‖U(t)‖₂ ≤ ‖U(0)‖₂ + t sup_r ‖TU(r)‖₂`, the two caps included.
-/

open MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse.Framed

open Bel (ChartPoint ChartSpace)
open DivCurl (arrayNorm_eq)

variable {s t : ℝ} (B : Framed s) {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ}

/-- The values of an array over one point of space. -/
def timeCurve (U : ι → ChartPoint → ℝ) (x : ChartSpace) (r : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => U i (r,x)

omit [Fintype ι] in
/-- The derivative of a function along a time line is `n T`. -/
theorem timeLine_entry {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab s)) (x : ChartSpace)
    {r : ℝ} (hr : r ∈ Icc 0 s) : HasDerivWithinAt (fun r => f (r,x))
      (B.n (r,x) * fderivWithin ℝ f (slab s) (r,x) (B.T (r,x))) (Icc 0 s) r := by
  have hz : (r,x) ∈ slab s := ⟨hr,mem_univ x⟩
  have hc : HasDerivWithinAt (fun r : ℝ => ((r,x) : ChartPoint)) (1,0) (Icc 0 s) r :=
    ((hasDerivAt_id r).prodMk (hasDerivAt_const r x)).hasDerivWithinAt
  have h := (hf.differentiableOn (by simp) _ hz).hasFDerivWithinAt.comp_hasDerivWithinAt r hc
    (show MapsTo (fun r : ℝ => ((r,x) : ChartPoint)) (Icc 0 s) (slab s) from
      fun u hu => ⟨hu,mem_univ x⟩)
  refine h.congr_deriv ?_
  have he : ((1:ℝ),(0:ChartSpace)) = B.n (r,x) • B.T (r,x) := by
    rw [Fields.T,Prod.smul_mk,smul_eq_mul,mul_inv_cancel₀ (B.n_pos hz).ne',smul_zero]
  rw [he,map_smul,smul_eq_mul]

theorem timeCurve_smooth (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s)) (x : ChartSpace) :
    ContDiffOn ℝ 1 (timeCurve U x) (Icc 0 s) := by
  refine contDiffOn_euclidean.mpr fun i => ?_
  exact ((hU i).of_le (by simp)).comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun u hu => ⟨hu,mem_univ x⟩

theorem timeCurve_deriv (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s)) (x : ChartSpace) {r : ℝ}
    (hr : r ∈ Icc 0 s) : HasDerivWithinAt (timeCurve U x)
      (B.n (r,x) • timeCurve (B.dt U) x r) (Icc 0 s) r := by
  have h := hasDerivWithinAt_pi.mpr fun i => B.timeLine_entry (hU i) x hr
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℝ).symm.hasFDerivAt.comp_hasDerivWithinAt r h

/-- The increment of an array over one point. -/
theorem timeCurve_increment (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s))
    (hn : ∀ z ∈ slab s, B.n z ≤ 1) (ht : t ∈ Icc 0 s) (x : ChartSpace) :
    ‖timeCurve U x t - timeCurve U x 0‖ₑ ≤
      ∫⁻ r in Icc 0 t, ENNReal.ofReal (len (B.dt U) (r,x)) := by
  rcases ht.1.eq_or_lt with h₀ | h₀
  · rw [← h₀,sub_self,enorm_zero]
    exact zero_le
  have hs : Icc 0 t ⊆ Icc 0 s := Icc_subset_Icc_right ht.2
  refine (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
    ((timeCurve_smooth hU x).mono hs) h₀.le).trans (setLIntegral_mono' measurableSet_Icc ?_)
  intro r hr
  have hz : (r,x) ∈ slab s := ⟨hs hr,mem_univ x⟩
  rw [((B.timeCurve_deriv hU x (hs hr)).mono hs).derivWithin (uniqueDiffOn_Icc h₀ r hr),
    ← ofReal_norm,norm_smul,Real.norm_of_nonneg (B.n_pos hz).le]
  refine ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (norm_nonneg _) (hn _ hz)).trans_eq ?_)
  exact (arrayNorm_eq fun i => B.dt U i (r,x)).symm

/-- The growth of the leaf norm of an array. -/
theorem leafSize_growth (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s)) (hn : ∀ z ∈ slab s, B.n z ≤ 1)
    (hl : ∀ r ∈ Icc 0 s, B.leaf r = B.leaf 0) (ht : t ∈ Icc 0 s) {K : ℝ≥0∞}
    (hK : ∀ r ∈ Icc 0 t, B.leafSize r 2 (B.dt U) ≤ K) :
    B.leafSize t 2 U ≤ B.leafSize 0 2 U + K * ENNReal.ofReal t := by
  have h₀ : (0:ℝ) ∈ Icc 0 s := ⟨le_rfl,B.length.le⟩
  have hs : Icc 0 t ⊆ Icc 0 s := Icc_subset_Icc_right ht.2
  have hd (i : ι) : ContinuousOn (B.dt U i) (slab s) :=
    (((hU i).fderivWithin B.unique (by simp)).clm_apply B.T_smooth).continuousOn
  let F : ChartSpace × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (len (B.dt U) ((projIcc 0 s B.length.le p.2).val,p.1))
  have hF : Measurable F := by
    have hc : Continuous fun p : ChartSpace × ℝ =>
        len (B.dt U) ((projIcc 0 s B.length.le p.2).val,p.1) :=
      (Fields.len_continuousOn hd).comp_continuous ((continuous_subtype_val.comp
        (continuous_projIcc.comp continuous_snd)).prodMk continuous_fst)
          fun p => ⟨(projIcc 0 s B.length.le p.2).property,mem_univ _⟩
    exact hc.measurable.ennreal_ofReal
  have hF' {r : ℝ} (hr : r ∈ Icc 0 t) (x : ChartSpace) :
      F (x,r) = ENNReal.ofReal (len (B.dt U) (r,x)) := by
    change ENNReal.ofReal (len (B.dt U) ((projIcc 0 s B.length.le r).val,x)) = _
    rw [projIcc_of_mem _ (hs hr)]
  have he (r : ℝ) (x : ChartSpace) : ‖len U (r,x)‖ₑ = ‖timeCurve U x r‖ₑ := by
    rw [← enorm_norm (timeCurve U x r)]
    exact congrArg (‖·‖ₑ) (arrayNorm_eq fun i => U i (r,x))
  have h₁ (x : ChartSpace) : ‖len U (t,x)‖ₑ ≤
      ‖((fun x => ‖len U (0,x)‖ₑ) + fun x => ∫⁻ r in Icc 0 t, F (x,r)) x‖ₑ := by
    rw [enorm_eq_self,Pi.add_apply,he,he]
    calc ‖timeCurve U x t‖ₑ = ‖timeCurve U x 0 + (timeCurve U x t - timeCurve U x 0)‖ₑ := by
          rw [add_sub_cancel]
      _ ≤ ‖timeCurve U x 0‖ₑ + ‖timeCurve U x t - timeCurve U x 0‖ₑ := enorm_add_le _ _
      _ ≤ _ := add_le_add le_rfl ((B.timeCurve_increment hU hn ht x).trans_eq
          (setLIntegral_congr_fun measurableSet_Icc fun r hr => (hF' hr x).symm))
  have hm : Measurable fun x : ChartSpace => ‖len U (0,x)‖ₑ :=
    ((Fields.len_continuousOn fun i => (hU i).continuousOn).comp_continuous
      (continuous_const.prodMk continuous_id) fun x => ⟨h₀,mem_univ _⟩).measurable.enorm
  haveI : SigmaFinite (B.leaf 0) := inferInstanceAs (SigmaFinite (volume.withDensity _))
  have h₂ : B.leafSize t 2 U ≤ eLpNorm ((fun x => ‖len U (0,x)‖ₑ) +
      fun x => ∫⁻ r in Icc 0 t, F (x,r)) 2 (B.leaf 0) := by
    rw [← hl t ht]
    exact eLpNorm_mono_enorm h₁
  refine h₂.trans ((eLpNorm_add_le hm.aestronglyMeasurable
    hF.lintegral_prod_right'.aestronglyMeasurable one_le_two).trans
      (add_le_add (eLpNorm_enorm _).le ?_))
  refine (Sharp.Background.minkowski one_le_two ENNReal.ofNat_lt_top hF).trans
    ((setLIntegral_mono' measurableSet_Icc fun r hr => ?_).trans_eq
      ((setLIntegral_const _ _).trans (by rw [Real.volume_Icc,sub_zero])))
  refine le_trans (le_of_eq ?_) (hK r hr)
  rw [← hl r (hs hr)]
  refine (congrArg (fun f => eLpNorm f 2 (B.leaf r)) (funext fun x => ?_)).trans (eLpNorm_enorm _)
  rw [hF' hr x]
  exact (Real.enorm_of_nonneg (len_nonneg _ _)).symm

end Curvature.Optical.Lapse.Framed
