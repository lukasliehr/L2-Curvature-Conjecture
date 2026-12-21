import Curvature.Bel.VacuumCurrent.Motion
import Curvature.Bel.Region.Extension

/-!
# Contracted curvature on the allowed side

For `st:fd021-1:vacuum-current`, identify the Ricci tensor of any
local representative by tracing the actual curvature. Its derivative
vanishes on the original side by uniqueness of the ambient derivative.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.Region

open Current VacuumDivergence Chart

variable (R : Region) {U : Set ChartPoint} {G : Current.Metric} {p : ChartPoint}

theorem ricci_zero (hG : IsMetricOn G U) (he : EqOn G R.g (R.O ∩ U)) (hp : p ∈ R.O)
    (hu : p ∈ U) : ricci G p = 0 := by
  obtain ⟨V,hv,hg,hg',hr⟩ := R.germ_spec hp
  have ha (X Y Z W : ChartPoint) : curvatureValue G p X Y Z W =
      curvatureValue (R.germ hp) p X Y Z W :=
    DFunLike.congr_fun ((R.curvature_eq hp hG hu he).symm.trans (R.curvature_eq hp hg hv hg'))
      ![X,Y,Z,W]
  rw [← hr]
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro Y
  rw [hG.ricci_eq_sum hu basis,hg.ricci_eq_sum hv basis]
  simp only [ha,he ⟨hp,hu⟩,hg' ⟨hp,hv⟩]

theorem derivative_bianchi (hG : IsMetricOn G U) (he : EqOn G R.g (R.O ∩ U))
    (hp : p ∈ R.O) (hu : p ∈ U) {e : Basis Slot ℝ ChartPoint}
    (hf : Observer.LorentzFrame (G p).toBilinForm e 0) :
    Bianchi (fun i => Rderiv e G p (e i)) := by
  have h₀ : ricci G =ᶠ[𝓝[R.O] p] 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hG.isOpen.mem_nhds hu)]
      with q hq hq'
    exact R.ricci_zero hG he hq hq'
  have dh := (hG.smooth_ricci.contDiffAt (hG.isOpen.mem_nhds hu)).differentiableAt (by simp)
  have hd : fderiv ℝ (ricci G) p = 0 := by
    rw [← fderivWithin_eq_fderiv (R.unique p hp) dh,h₀.fderivWithin_eq (h₀.eq_of_nhdsWithin hp)]
    simp
  constructor
  · intro i c j
    have H := hG.contracted_curvature hu e (e i) (e c) (e j)
    rw [formD_apply dh,formD_apply dh,hd,R.ricci_zero hG he hp hu,
      IsMetricOn.signed_inverse (B := G p) (b := e) (ε := WeylArray.sign)
        (fun i => (sq _).symm.trans (WeylArray.sign_sq i)) hf] at H
    simpa [Rderiv,Matrix.diagonal_apply,ite_mul] using H
  · exact fun _ _ _ _ _ => hG.second_bianchi hu _ _ _ _ _
  · exact fun _ _ _ _ _ => hG.curvatureD_swap_first hu _ _ _ _ _

end Curvature.Bel.Region
