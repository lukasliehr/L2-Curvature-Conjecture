import Curvature.Exterior.WaveFormula.Basic

/-!
# Geometric interpretation of the coefficients

For `st:fd094-2:wave-formula`, the product metric has negative
time coefficient and positive spatial block. The geometric second
form on the interior is exactly the signed time derivative used
for the continuous cap values.
-/

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.WaveFormula

open Angular (Sphere Space)
open Optical.NormalData (Event)
open Initial.ConnectionTrace (bilinear)
open RicciCoordinates (form basis basis_apply form_axis gram_form)
open NormalFoliation (time mean)

variable {Λ R R₀ S t : ℝ} (d : ScaledPhase Λ R R₀ S) {z : Event}

theorem leaf_smooth :
    ContDiffOn ℝ ∞ (leaf d) (Optical.Slab.side (Icc 0 S) Space) :=
  bilinear.contDiff.comp_contDiffOn d.smooth_g.smooth

theorem metric_smooth :
    ContDiffOn ℝ ∞ (metric d) (Optical.Slab.side (Icc 0 S) Space) :=
  ((d.smooth_n.smooth.pow 2).neg.smul contDiffOn_const).add
    (contDiffOn_const.clm_comp ((leaf_smooth d).clm_comp contDiffOn_const))

theorem metric_injective (ht : z.1 ∈ Icc 0 S) : Function.Injective (metric d z) := by
  intro u v he
  have hh := DFunLike.congr_fun he (time Space)
  rw [metric_apply,metric_apply] at hh
  simp only [time,mul_one,map_zero,add_zero] at hh
  refine Prod.ext (mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2
    (lapse_pos d ht z.2).ne')) hh)
    ((RicciCoordinates.form_invertible (positive d ht z.2).det_pos.ne').injective ?_)
  ext w
  have h := DFunLike.congr_fun he (0,w)
  rw [metric_apply,metric_apply] at h
  simpa only [mul_zero,zero_add] using! h

theorem block : NormalFoliation.Block (inside S) d.n (leaf d) (metric d) := by
  have hb : Chart.IsMetricOn (metric d) (inside S) := by
    refine ⟨inside_open _,(metric_smooth d).mono (inside_subset _),?_,fun _ hz =>
      Chart.Form.invertible_of_injective (metric_injective d (inside_subset S hz).1)⟩
    intro z hz u v
    rw [metric_apply,metric_apply,mul_right_comm,leaf,
      RicciCoordinates.form_symm (d.symmetric z.1 (inside_subset S hz).1 z.2)]
  refine ⟨hb,d.smooth_n.smooth.mono (inside_subset _),
    fun z hz => lapse_pos d (inside_subset S hz).1 z.2,
    (leaf_smooth d).mono (inside_subset _),?_,fun z _ => metric_apply d z⟩
  intro z hz v hv
  rw [leaf,Parabolic.Graph.form_inner]
  exact Star.μ_pos (positive d (inside_subset S hz).1 z.2) hv

theorem second (ht : t ∈ Ioo 0 S) (x : Space) :
    form (k d t x) = NormalFoliation.k d.n (metric d) (t,x) := by
  have hz : (t,x) ∈ inside S := ⟨ht,mem_univ _⟩
  have hg := ((d.smooth_g.smooth.mono (inside_subset _)).contDiffAt
    ((inside_open _).mem_nhds hz)).differentiableAt (by simp)
  have he : derivWithin (fun v => d.g (v,x)) (Icc 0 S) t =
      fderiv ℝ d.g (t,x) (time Space) :=
    ((hg.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc d.time.1 t (Ioo_subset_Icc_self ht))
  have hd : fderiv ℝ (leaf d) (t,x) = bilinear.comp (fderiv ℝ d.g (t,x)) :=
    (bilinear.hasFDerivAt.comp (t,x) hg.hasFDerivAt).fderiv
  unfold k
  rw [he]
  change bilinear (_ • _) = _
  rw [map_smul]
  ext u v
  have hm := (block d).metric_evolution hz u v
  rw [hd,ContinuousLinearMap.comp_apply] at hm
  rw [smul_apply,smul_apply,smul_eq_mul,hm]
  have hn := (block d).positive _ hz
  field_simp

theorem mean_zero (hm : Maximal d) (hz : z ∈ inside S) :
    mean (leaf d) (NormalFoliation.k d.n (metric d)) z = 0 := by
  rw [(block d).mean_coordinates hz (basis 3),leaf,gram_form]
  simp_rw [← second d hz.1 z.2,basis_apply,form_axis]
  exact hm z.1 hz.1 z.2

end Curvature.Exterior.WaveFormula
