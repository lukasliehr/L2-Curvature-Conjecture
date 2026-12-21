import Curvature.Sharp.Frame.TestBounds.Basic
import Curvature.Measure.Holder

/-!
# L² size of the moving-frame correction

The Euclidean fourth norm is bounded by the geometric mean of
the zeroth and first derivative norms. This is what permits
absorption without assuming that the frame derivatives are small.
-/

open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis Hs Gradient Complexified classicalGradient)
open Sobolev.Complexified (embed)
open PlaneSobolev (C)
variable {K : ℝ} {r : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 550000

namespace Leaf
variable (L : Leaf K) {f : X → ListSpace r}
    {u : Hs.realSpace 1 2 (ListSpace r)}

theorem rows_continuous (hf : ContDiff ℝ ∞ f) : Continuous (L.rows f) := by
  have hh := (contDiffOn_univ.mp (L.derivative_smooth isOpen_univ hf.contDiffOn)).continuous
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ListSpace r)).comp
    (continuous_pi fun i => hh.clm_apply continuous_const)

theorem shiftRows_continuous (hf : ContDiff ℝ ∞ f) : Continuous (L.shiftRows f) := by
  have he : L.shiftRows f = classicalGradient f - L.rows f := by rw [L.rows_eq,sub_sub_cancel]
  rw [he]
  exact (Sobolev.classicalGradient_continuous (hf.of_le (by simp))).sub (L.rows_continuous hf)

theorem shift_estimate (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    MemLp (L.shiftRows f) 2 volume ∧
    (eLpNorm (L.shiftRows f) 2 volume).toReal ≤
      (√2 * r * √K) * K * (eLpNorm f 4 volume).toReal := by
  have hm : MemLp f 4 volume := hf.continuous.memLp_of_hasCompactSupport hk
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨hs,he,ht,_⟩ := holder_of_ae_le_mul
    (ENNReal.HolderTriple.inv_add_inv_eq_inv 4 4 2) L.mem_four hm
    (L.shiftRows_continuous hf).aestronglyMeasurable (by positivity : 0 ≤ √2 * r * √K)
    (.of_forall fun x => by
      rw [Real.norm_of_nonneg (L.length_nonneg x)]
      exact L.change_bound f x)
  have hh := ENNReal.toReal_mono ht.ne he
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hh
  exact ⟨hs,hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal L.P.pos.le L.bound)
      (by positivity)) ENNReal.toReal_nonneg)⟩

theorem euclidean_norms (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hu : ⇑(Hs.realPhysical zero_le_one u) =ᵐ[volume] f) :
    let z := (eLpNorm f 2 volume).toReal
    let x := (eLpNorm (classicalGradient f) 2 volume).toReal
    ‖u‖^2 = z^2 + x^2 ∧ (eLpNorm f 4 volume).toReal ≤ C (1/2) * √(z*x) := by
  intro z x
  have hf' : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hm := Sobolev.classicalGradient_memLp hf' hk 2
  let G := hm.toLp _
  have hg : Sobolev.HasWeakGradient ⊤ (Hs.realPhysical zero_le_one u) G := by
    refine ⟨((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _,fun i => ?_⟩
    refine (Sobolev.hasWeakDeriv_of_contDiffOn (μ := volume) hf'.contDiffOn (axis i)).congr
      (ae_restrict_of_ae hu.symm) (ae_restrict_of_ae ?_)
    filter_upwards [hm.coeFn_toLp] with y hy
    change G y = _ at hy
    rw [hy]
    rfl
  have hz : ‖Hs.realPhysical zero_le_one u‖ = z := by rw [Lp.norm_def,eLpNorm_congr_ae hu]
  have hx : ‖G‖ = x := Lp.norm_toLp ..
  refine ⟨by rw [Hs.real_norm_one_sq hg,hz,hx],?_⟩
  have hb := PlaneSobolev.real_four_sq u G hg
  rw [eLpNorm_congr_ae hu] at hb
  have hc := (PlaneSobolev.C_pos PlaneSobolev.half_range).le
  have he := ENNReal.toReal_mono (by finiteness) hb
  rw [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc,toReal_enorm,toReal_enorm,hz,hx] at he
  have hp : 0 ≤ z*x := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  apply le_of_sq_le_sq _ (mul_nonneg hc (Real.sqrt_nonneg _))
  rwa [mul_pow,Real.sq_sqrt hp]

end Leaf
end Curvature.Sharp.Frame
