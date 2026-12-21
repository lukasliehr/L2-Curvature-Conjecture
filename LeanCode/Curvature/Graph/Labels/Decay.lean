import Curvature.Graph.Labels.Basic
import Curvature.Sobolev.Morrey
import Curvature.Weighted.Elliptic.Weaker

/-!
# Decay of the end gradient

The Morrey estimate on translated unit balls uses only the restricted
fourth norms of the first and second derivatives. Both fourth norms
are small outside a common large ball.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Graph.Labels

open Weighted (X Region exterior gradient hessian vol LocalSobolev)
open Sobolev (classicalGradient HasWeakGradient Morrey.Bounds)

variable {U : Region} {f : X → ℝ} {a : ℝ}

theorem classical_continuous (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (classicalGradient f) U :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun _ =>
    ((hf.fderiv_of_isOpen U.isOpen (by simp : (0:ℕ∞ω)+1 ≤ 1)).continuousOn.clm_apply
      continuousOn_const))

theorem classical_weak (hf : ContDiffOn ℝ 1 f U) :
    HasWeakGradient U f (classicalGradient f) :=
  ⟨hf.continuousOn.locallyIntegrableOn U.isOpen.measurableSet,
    fun i => Sobolev.hasWeakDeriv_of_contDiffOn hf (Sobolev.axis i)⟩

theorem fourth_tail {V : Type*} [NormedAddCommGroup V] {F : X → V}
    (h : MemLp F 4 (vol (exterior a))) :
    Tendsto (fun r => eLpNorm F 4 (vol (exterior r))) atTop (𝓝 0) := by
  have hm := (memLp_indicator_iff_restrict (exterior a).isOpen.measurableSet).mpr h
  have ht := Sobolev.tendsto_eLpNorm_tail (by norm_num) (by finiteness) hm
    (fun r => (exterior r : Set X)) (fun r => (exterior r).isOpen.measurableSet)
    (fun _ _ hx => (show _ < _ from hx).le)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop a] with r hr
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem (exterior r).isOpen.measurableSet] with x hx
  exact indicator_of_mem (show x ∈ (exterior a : Set X) from hr.trans_lt hx) _

def morreyCost :=
  ENNReal.ofReal (max (Sobolev.Morrey.unitVolume 3 ^ (-1 / 4:ℝ)) (Sobolev.Morrey.constant 3 4)) *
    ENNReal.ofReal ((Extension.Ball.Density.Cutoff.standard 3).M₁ 1 4)

theorem morreyCost_finite : morreyCost < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem on_unit (hf : ContDiffOn ℝ 1 f U) (hu : LocalSobolev U 2 f)
    (hg : MemLp (classicalGradient f) 4 (vol U)) (hh : MemLp (hessian U f) 4 (vol U))
    {x : X} (hx : ball x 1 ⊆ U) :
    ‖classicalGradient f x‖ₑ ≤ morreyCost *
      (eLpNorm (classicalGradient f) 4 (volume.restrict (ball x 1)) +
        eLpNorm (hessian U f) 4 (volume.restrict (ball x 1))) := by
  have he := (hu.of_le (by decide : 1 ≤ 2)).gradient_unique (classical_weak hf)
  have hc := classical_continuous hf
  have hw : HasWeakGradient (Sobolev.Ball.region x 1) (classicalGradient f) (hessian U f) := by
    refine ⟨(hc.mono hx).locallyIntegrableOn measurableSet_ball,fun i =>
      ((hu.weak_derivative_gradient.2 i).congr he EventuallyEq.rfl).restrict hx⟩
  have hp : (↑(3:ℕ):ℝ) < 4 := by norm_num
  have hd := Sobolev.Morrey.on_ball hp zero_lt_one
    (by rw [ENNReal.ofReal_ofNat]; exact hg.mono_measure (Measure.restrict_mono_set _ hx))
    (by rw [ENNReal.ofReal_ofNat]; exact hh.mono_measure (Measure.restrict_mono_set _ hx)) hw
  obtain ⟨_,v,_,_,_,_,_,hv,hb,heq⟩ := hd
  have hy : x ∈ ball x 1 := mem_ball_self zero_lt_one
  have ht := (hv.combined hp hb).2
  rw [heq _ (hc.mono hx) EventuallyEq.rfl hy]
  simp only [ENNReal.ofReal_ofNat] at ht
  rw [morreyCost,mul_assoc]
  exact (le_iSup₂_of_le x hy le_rfl).trans ht

/-- An explicit formulation of convergence along the end. -/
theorem gradient_decay (hf : ContDiffOn ℝ 1 f (exterior a)) (hu : LocalSobolev (exterior a) 2 f)
    (hg : MemLp (classicalGradient f) 4 (vol (exterior a)))
    (hh : MemLp (hessian (exterior a) f) 4 (vol (exterior a))) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, a ≤ R ∧ ∀ x : X, R < ‖x‖ → ‖classicalGradient f x‖ < ε := by
  intro ε hε
  have ht := ENNReal.Tendsto.const_mul ((fourth_tail hg).add (fourth_tail hh))
    (.inr morreyCost_finite.ne)
  rw [zero_add,mul_zero] at ht
  obtain ⟨r,hr,he⟩ := ((eventually_ge_atTop a).and
    (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))).exists
  refine ⟨r+1,by linarith,fun x hx => ?_⟩
  have hs : ball x 1 ⊆ (exterior r : Set X) := by
    intro y hy
    rw [mem_ball,dist_eq_norm,norm_sub_rev] at hy
    exact show r < ‖y‖ from by linarith [norm_sub_norm_le x y]
  refine (ENNReal.ofReal_lt_ofReal_iff hε).mp ?_
  rw [ofReal_norm]
  exact (on_unit hf hu hg hh (fun y hy => hr.trans_lt (hs hy))).trans_lt
    (lt_of_le_of_lt (mul_le_mul_right (add_le_add
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hs))
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hs))) _) he)

end Curvature.Graph.Labels
