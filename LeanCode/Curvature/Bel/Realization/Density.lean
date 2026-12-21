import Curvature.Bel.Region.Current
import Curvature.Bel.Region.Extension
import Curvature.Bel.Cuts.Divergence
import Curvature.Measure.Divergence.Weight

/-!
# Weighted divergence in time and space coordinates

For Lemma 19.42 (`st:fd021-1:realization`). Product coordinates carry
the max norm in the calculus. The metric determinant is taken in the
fixed coordinate basis. Jacobi's formula in that basis gives the
density derivative with no inner product assumption on the product norm.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Region
open Chart

def metricWeight (G : ChartPoint → Form ChartPoint) (p : ChartPoint) :=
  Real.sqrt |(gram (G p) basis).det|

variable {G : ChartPoint → Form ChartPoint} {U : Set ChartPoint} {p : ChartPoint}

theorem weight_smooth (hG : IsMetricOn G U) : ContDiffOn ℝ ∞ (metricWeight G) U := by
  have hd : ContDiffOn ℝ ∞ (fun q => (gram (G q) basis).det) U := by
    simp only [Matrix.det_apply',gram_apply]
    apply ContDiffOn.sum
    intro σ _
    apply contDiffOn_const.mul
    apply contDiffOn_prod
    intro i _
    exact (hG.smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hn := fun q hq => gram_det_ne_zero (hG.invertible q hq) basis
  exact (hd.abs hn).sqrt fun q hq => abs_ne_zero.mpr (hn q hq)

private theorem gram_trace (hG : IsMetricOn G U) (hp : p ∈ U) (v : ChartPoint) :
    ((gram (G p) basis)⁻¹ * gram (fderiv ℝ G p v) basis).trace =
      2 * traceL (christoffel G p v) := by
  rw [traceL_eq_sum _ basis, Matrix.trace, two_mul]
  simp only [Matrix.diag_apply, Matrix.mul_apply, gram_apply, hG.compatible hp,
    mul_add, Finset.sum_add_distrib, hG.coord_inverse_gram hp basis]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [hG.inverse_gram_symm hp basis k i]
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [hG.symm p hp (basis k)]

open scoped Matrix.Norms.Elementwise in
theorem weight_deriv (hG : IsMetricOn G U) (hp : p ∈ U) (v : ChartPoint) :
    fderiv ℝ (metricWeight G) p v = metricWeight G p * traceL (christoffel G p v) := by
  let c (s : ℝ) := p + s • v
  have hc : c 0 = p := by simp [c]
  let L : Form ChartPoint →L[ℝ] Matrix Slot Slot ℝ :=
    LinearMap.toContinuousLinearMap {
      toFun := fun B => gram B basis
      map_add' := by intro A B; ext i j; simp [gram_apply]
      map_smul' := by intro r B; ext i j; simp [gram_apply] }
  have hx : HasDerivAt c v 0 := by
    simpa [c] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have dG : DifferentiableAt ℝ G (c 0) := by
    rw [hc]
    exact (hG.smooth.contDiffAt (hG.isOpen.mem_nhds hp)).differentiableAt (by simp)
  have he := dG.hasFDerivAt.comp_hasDerivAt 0 hx
  rw [hc] at he
  have hd : HasDerivAt (fun s => gram (G (c s)) basis)
      (gram (fderiv ℝ G p v) basis) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 he
  have hn := gram_det_ne_zero (hG.invertible p hp) basis
  have hdet := (hasDerivAt_log_abs_det hd (by rwa [hc])).2
  rw [hc,gram_trace hG hp] at hdet
  have hlog : HasDerivAt (Real.log ∘ metricWeight G ∘ c) (traceL (christoffel G p v)) 0 := by
    simpa only [Function.comp_def,metricWeight,Real.log_sqrt (abs_nonneg _),
      mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using hdet.div_const 2
  have dw : DifferentiableAt ℝ (metricWeight G) (c 0) := by
    rw [hc]
    exact ((weight_smooth hG).contDiffAt (hG.isOpen.mem_nhds hp)).differentiableAt (by simp)
  have hw : 0 < metricWeight G p := Real.sqrt_pos.mpr (abs_pos.mpr hn)
  have hw' := dw.hasFDerivAt.comp_hasDerivAt 0 hx
  rw [hc] at hw'
  have hl := hw'.log (by rw [Function.comp_apply,hc]; exact hw.ne')
  rw [Function.comp_apply,hc] at hl
  exact ((div_eq_iff hw.ne').mp (hl.unique hlog)).trans (mul_comm _ _)

theorem divergence_weight (hG : IsMetricOn G U) (hp : p ∈ U)
    {Y : ChartPoint → ChartPoint} (hY : DifferentiableAt ℝ Y p) :
    Cuts.divergence (fun q => metricWeight G q • Y q) p =
      metricWeight G p * ∑ i, basis.dualBasis i
        (fderiv ℝ Y p (basis i) + christoffel G p (basis i) (Y p)) := by
  have hd := ((weight_smooth hG).contDiffAt (hG.isOpen.mem_nhds hp)).differentiableAt (by simp)
  rw [Cuts.divergence_smul hd hY, weight_deriv hG hp, ← mul_add, traceL_eq_sum _ basis,
    Cuts.divergence_eq basis]
  simp only [map_add, Finset.sum_add_distrib, Basis.dualBasis_apply,
    hG.christoffel_symm hp (Y p)]

variable (R : Region) {P : ChartPoint → ChartPoint →L[ℝ] ℝ}

theorem density_pos (hp : p ∈ R.O) : 0 < R.density p :=
  Real.sqrt_pos.mpr (abs_pos.mpr (gram_det_ne_zero (R.invertible hp) basis))

theorem smooth_density : ChartSmooth R.O R.density := by
  intro p hp
  obtain ⟨U,G,hu,hG,he,_⟩ := R.metric p hp
  refine ⟨metricWeight G,U,hG.isOpen,hu,weight_smooth hG,fun q hq => ?_⟩
  rw [metricWeight,he hq]
  rfl

theorem smooth_current (hP : ChartSmooth R.O P) : ChartSmooth R.O (R.current P) := by
  intro p hp
  obtain ⟨U,G,hu,hG,he,_⟩ := R.metric p hp
  obtain ⟨Q,V,ho,hv,hQ,hq⟩ := hP p hp
  refine ⟨fun z => -(G z).inverse (Q z),U ∩ V,hG.isOpen.inter ho,⟨hu,hv⟩,
    ((hG.smooth_inverse.mono inter_subset_left).clm_apply (hQ.mono inter_subset_right)).neg,
    fun z hz => ?_⟩
  dsimp only
  rw [he ⟨hz.1,hz.2.1⟩,hq ⟨hz.1,hz.2.2⟩]
  rfl

def weightedCurrent (P : ChartPoint → ChartPoint →L[ℝ] ℝ) (p : ChartPoint) :=
  R.density p • R.current P p

theorem smooth_weightedCurrent (hP : ChartSmooth R.O P) :
    ChartSmooth R.O (R.weightedCurrent P) := by
  intro p hp
  obtain ⟨m,U,ho,hu,hm,h₁⟩ := R.smooth_density p hp
  obtain ⟨J,V,hv,hv',hJ,h₂⟩ := R.smooth_current hP p hp
  exact ⟨fun q => m q • J q,U ∩ V,ho.inter hv,⟨hu,hv'⟩,
    (hm.mono inter_subset_left).smul (hJ.mono inter_subset_right),
    fun _ h => congrArg₂ (· • ·) (h₁ ⟨h.1,h.2.1⟩) (h₂ ⟨h.1,h.2.2⟩)⟩

end Region
end Curvature.Bel
