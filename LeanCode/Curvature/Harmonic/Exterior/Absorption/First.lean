import Curvature.Harmonic.Exterior.Absorption.Cutoff

/-!
# First-order exterior cutoff estimates and passage to the end

The Sobolev estimate for the differentiated field uses the same
two-sided cutoff as the Hessian estimate. The last limiting argument
requires no a priori integrability of the uncut field at infinity.

See `st:a3-harmonic-order:coordinates`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open RicciCoordinates (Mat part)
open Sobolev Extension.Ball.Density
open Weighted (exterior vol)

variable {r N B D : ℝ} {θ W F : X → ℝ} {a : X → Mat 3}

def absorptionConstant := 1 + 189 * cutoffConstant + 3 * S₃ * cutoffConstant

theorem absorptionConstant_ge : 1 ≤ absorptionConstant := by
  have hc := cutoffConstant_ge
  have hs := S₃_pos
  unfold absorptionConstant
  nlinarith

theorem exterior_part_smooth (hw : ContDiffOn ℝ ∞ W (exterior r)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (part i W) (exterior r) :=
  (hw.fderiv_of_isOpen (exterior r).isOpen (by simp)).clm_apply contDiffOn_const

namespace Cutoff

variable (h : Cutoff r θ) (hw : ContDiffOn ℝ ∞ W (exterior (r+1)))

include h

theorem product_support : tsupport (θ * W) ⊆ exterior (r+1) :=
  tsupport_mul_subset_left.trans h.support

include hw

theorem product_smooth : ContDiff ℝ ∞ (θ * W) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ exterior (r+1)
  · exact h.smooth.contDiffAt.mul (hw.contDiffAt ((exterior _).isOpen.mem_nhds hx))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun he => hx (h.product_support he)))

theorem finite : MemLp (θ * W) 2 volume :=
  (h.product_smooth hw).continuous.memLp_of_hasCompactSupport h.compact.mul_right

private theorem multiplied {φ : X → ℝ} (hf : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ tsupport θ) (hc : ∀ x, |φ x| ≤ cutoffConstant)
    (hw₂ : eLpNorm W 2 (vol (exterior (r+1))) ≤ ENNReal.ofReal B) (_hB : 0 ≤ B) :
    MemLp (φ * W) 2 volume ∧ eLpNorm (φ * W) 2 volume ≤ ENNReal.ofReal (cutoffConstant * B) := by
  have hk : HasCompactSupport φ :=
    (show IsCompact (tsupport θ) from h.compact).of_isClosed_subset (isClosed_tsupport _) hs
  have hsub : tsupport (φ * W) ⊆ exterior (r+1) :=
    tsupport_mul_subset_left.trans (hs.trans h.support)
  have he : ContDiff ℝ ∞ (φ * W) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ exterior (r+1)
    · exact hf.contDiffAt.mul (hw.contDiffAt ((exterior _).isOpen.mem_nhds hx))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun hz => hx (hsub hz)))
  refine ⟨he.continuous.memLp_of_hasCompactSupport hk.mul_right,?_⟩
  rw [← eLpNorm_restrict_eq_of_support_subset ((subset_tsupport _).trans hsub),
    ENNReal.ofReal_mul (zero_le_one.trans cutoffConstant_ge)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2).trans (mul_le_mul_right hw₂ _)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)

theorem first_times (hB : 0 ≤ B)
    (hw₂ : eLpNorm W 2 (vol (exterior (r+1))) ≤ ENNReal.ofReal B) (i : Fin 3) :
    MemLp (part i θ * W) 2 volume ∧
    eLpNorm (part i θ * W) 2 volume ≤ ENNReal.ofReal (cutoffConstant * B) :=
  h.multiplied hw ((h.smooth.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const)
    (tsupport_fderiv_apply_subset ℝ _) (fun x => h.first x i) hw₂ hB

theorem second_times (hB : 0 ≤ B)
    (hw₂ : eLpNorm W 2 (vol (exterior (r+1))) ≤ ENNReal.ofReal B) (i j : Fin 3) :
    MemLp (part i (part j θ) * W) 2 volume ∧
    eLpNorm (part i (part j θ) * W) 2 volume ≤ ENNReal.ofReal (cutoffConstant * B) := by
  have hh : ContDiff ℝ ∞ (part j θ) :=
    (h.smooth.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const
  exact h.multiplied hw ((hh.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const)
    ((tsupport_fderiv_apply_subset ℝ _).trans (tsupport_fderiv_apply_subset ℝ _))
    (fun x => h.second x i j) hw₂ hB

theorem product_part (i : Fin 3) :
    part i (θ * W) = θ * part i W + part i θ * W := by
  funext x
  by_cases hx : x ∈ exterior (r+1)
  · have hd := (hw.contDiffAt ((exterior _).isOpen.mem_nhds hx)).differentiableAt (by simp)
    rw [part,fderiv_mul (h.smooth.differentiable (by simp) x) hd]
    simp only [add_apply,smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply,part]
    ring
  · have hv : θ * W =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun he => hx (h.product_support he))
    have ht : θ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun he => hx (h.support he))
    simp [part,hv.fderiv_eq (𝕜 := ℝ),ht.eq_of_nhds,ht.fderiv_eq (𝕜 := ℝ)]

theorem six (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hw₂ : eLpNorm W 2 (vol (exterior (r+1))) ≤ ENNReal.ofReal B)
    (hd : ∀ i, eLpNorm (θ * part i W) 2 volume ≤ ENNReal.ofReal D) :
    eLpNorm (θ * W) 6 volume ≤ ENNReal.ofReal (absorptionConstant * (B + D)) := by
  have hsm := (h.product_smooth hw).of_le (by simp : (1:ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hk : HasCompactSupport (θ * W) := h.compact.mul_right
  have hg := classicalGradient_memLp hsm hk (2:ℝ≥0∞)
  have hs := S₃_pos
  have hc := cutoffConstant_ge
  have hi (i : Fin 3) : eLpNorm (fun x => classicalGradient (θ * W) x i) 2 volume ≤
      ENNReal.ofReal (D + cutoffConstant * B) := by
    change eLpNorm (part i (θ * W)) _ _ ≤ _
    rw [h.product_part hw,ENNReal.ofReal_add hD (mul_nonneg (zero_le_one.trans hc) hB)]
    have hi := h.first_times hw hB hw₂ i
    exact (eLpNorm_add_le (h.finite (exterior_part_smooth hw i)).1 hi.1.1 (by norm_num)).trans
      (add_le_add (hd i) hi.2)
  have hh := (eLpNorm_gradient_le_sum (G := classicalGradient (θ * W)) (by norm_num : 1 ≤ (2:ℝ≥0∞))
    (fun i => (hg.eval_piLp i).1)).trans (Finset.sum_le_sum (fun i _ => hi i))
  refine (sobolev_three_smooth hsm hk).trans ((mul_le_mul_right hh _).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hs.le]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  have hc' : 0 ≤ cutoffConstant := zero_le_one.trans hc
  unfold absorptionConstant
  nlinarith [mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hc)) hD,mul_nonneg hc' (add_nonneg hB hD)]

end Cutoff

theorem fatou (hr : 0 < r) (hw : ContDiffOn ℝ ∞ W (exterior (r+1)))
    (h : ∀ θ, Cutoff r θ → eLpNorm (θ * W) 2 volume ≤ ENNReal.ofReal B) :
    eLpNorm W 2 (vol (exterior (r+2))) ≤ ENNReal.ofReal B := by
  obtain ⟨θ,hθ,he⟩ := exists_cutoffs hr
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun n => θ n * W)
    (.of_forall fun n => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h _ (hθ n)))
    (fun n => (((hθ n).finite hw).restrict _).1) ?_
  filter_upwards [ae_restrict_mem (exterior (r+2)).isOpen.measurableSet] with x hx
  exact EventuallyEq.tendsto ((he x hx).mono fun n hn => by dsimp only; rw [Pi.mul_apply,hn,one_mul])

end Curvature.Harmonic.ExteriorChart
