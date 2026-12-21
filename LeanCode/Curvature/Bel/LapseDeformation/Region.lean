import Curvature.Bel.LapseDeformation.Chart
import Curvature.Bel.Region
import Curvature.Bel.Region.Extension

/-!
# Acceleration on a relative comparison chart

Lemma 19.46 (`st:fd021-1:lapse-deformation`) in the actual product
coordinates. The time function already extends to the ambient space.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.Region

variable (R : Region) {p : ChartPoint} {U : Set ChartPoint}
    {G : ChartPoint → Chart.Form ChartPoint}

theorem connection_eq (hp : p ∈ R.O) (hu : p ∈ U) (hg : Chart.IsMetricOn G U)
    (he : EqOn G R.g (R.O ∩ U)) (X Y : ChartPoint) :
    connection R.O R.g p X Y = Chart.christoffel G p X Y := by
  rw [connection,Chart.christoffel_apply,← he ⟨hp,hu⟩,
    ChartSmooth.derivative_eq R.unique hg.isOpen hg.smooth he hp hu]

theorem acceleration (hp : p ∈ R.O) (X Z : ChartPoint) (hz : Z.1 = 0) :
    R.g p (D R.O R.g R.T p X) (R.T p) = 0 ∧
    R.g p (D R.O R.g R.T p (R.T p)) Z = fderivWithin ℝ (Real.log ∘ R.n) R.O p Z := by
  obtain ⟨U,G,hu,hg,he,_⟩ := R.metric p hp
  obtain ⟨m,hm,hm'⟩ := R.smoothn.extend_chart R.openW
  obtain ⟨Y,hY,hY'⟩ := R.smoothT.extend_chart R.openW
  have hn := (hm.contDiffAt (R.openW.mem_nhds hp.1)).differentiableAt (by simp)
  have hy := (hY.contDiffAt (R.openW.mem_nhds hp.1)).differentiableAt (by simp)
  have hn' : 0 < m p := (hm' hp).symm ▸ (R.lapse p hp).1
  let t := ContinuousLinearMap.fst ℝ ℝ ChartSpace
  have hf : ∀ᶠ q in 𝓝[R.O] p, G q (Y q) (Y q) = -1 ∧
      ∀ v, G q (Y q) v = -m q * fderiv ℝ t q v := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hg.isOpen.mem_nhds hu)]
      with q hq hqu
    rw [he ⟨hq,hqu⟩,hY' hq,hm' hq,t.hasFDerivAt.fderiv]
    exact ⟨R.unit q hq,R.normal q hq⟩
  have hz' : fderiv ℝ t p Z = 0 := by rw [t.hasFDerivAt.fderiv]; exact hz
  have h := LapseDeformation.chart (R.unique p hp) hp hg hu hy hn t.contDiff.contDiffAt hn'
    (hf.mono fun _ h => h.1) (hf.mono fun _ h => h.2) X Z hz'
  have hl : fderivWithin ℝ (Real.log ∘ R.n) R.O p = (m p)⁻¹ • fderiv ℝ m p := by
    have hh := (Real.hasDerivAt_log hn'.ne').comp_hasFDerivAt p hn.hasFDerivAt
    have heq : EqOn (Real.log ∘ R.n) (Real.log ∘ m) R.O :=
      fun q hq => congrArg Real.log (hm' hq).symm
    rw [fderivWithin_congr heq (heq hp),fderivWithin_eq_fderiv (R.unique p hp) hh.differentiableAt,
      hh.fderiv]
  have hy' : fderivWithin ℝ R.T R.O p = fderiv ℝ Y p :=
    ChartSmooth.derivative_eq R.unique R.openW hY (fun _ hx => hY' hx.1) hp hp.1
  simp only [D,hy',R.connection_eq hp hu hg he,hl,smul_apply,smul_eq_mul]
  rw [← hY' hp,← he ⟨hp,hu⟩]
  exact h

end Curvature.Bel.Region
