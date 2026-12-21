import Curvature.Weighted.Elliptic.Completion.Approximation.Cutoff
import Curvature.Sobolev.Three

/-!
# Multiplication of Euclidean approximants by a chart cutoff

For `st:weighted-elliptic-a:AE-complete`, inside the prescribed closed
set the multiplier fixes each germ. Off this set the target and its
weak differential vanish. Hölder with exponents three and six then
controls the extra term on the whole coordinate space.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Weighted.Elliptic
open Sobolev (classicalGradient Gradient HasWeakGradient)

namespace ChartCutoff

variable {F O : Set X} {b : X → ℝ} (hb : ChartCutoff F O b)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z v : X → E} {D : X → Gradient 3 E}

/-- The correction term in the product rule, with all coordinate
directions in the same Hilbert tuple as the weak gradient. -/
def correction (b : X → ℝ) (v : X → E) (x : X) : Gradient 3 E :=
  WithLp.toLp 2 fun i => classicalGradient b x i • v x

theorem correction_norm (b : X → ℝ) (v : X → E) (x : X) :
    ‖correction b v x‖ = ‖classicalGradient b x‖ * ‖v x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Sobolev.gradient_norm_sq,mul_pow,Sobolev.gradient_norm_sq,Finset.sum_mul]
  simp only [correction,PiLp.toLp_apply,norm_smul,mul_pow]

include hb

theorem norm_le (x : X) : ‖b x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (hb.range x).1]
  exact (hb.range x).2

theorem mem_gradient : MemLp (classicalGradient b) 3 volume := by
  have hc : HasCompactSupport (classicalGradient b) :=
    hb.derivative.comp_left (g := fun D : X →L[ℝ] ℝ =>
      (WithLp.toLp 2 fun i => D (Sobolev.axis i) : Gradient 3 ℝ)) (by ext; simp)
  exact (Sobolev.classicalGradient_continuous (hb.smooth.of_le (by simp))).memLp_of_hasCompactSupport hc

theorem gradient_product (hv : ContDiff ℝ ∞ v) (x : X) :
    classicalGradient (b • v) x = b x • classicalGradient v x + correction b v x := by
  refine PiLp.ext fun i => ?_
  simp only [classicalGradient,correction,PiLp.add_apply,PiLp.smul_apply,PiLp.toLp_apply,
    fderiv_smul (hb.smooth.differentiable (by simp) x) (hv.differentiable (by simp) x),
    add_apply,smul_apply,ContinuousLinearMap.smulRight_apply]

theorem fixed {x : X} (hx : x ∈ F) (v : X → E) : b • v =ᶠ[𝓝 x] v := by
  filter_upwards [hb.plateau x hx] with y hy
  rw [Pi.smul_apply',hy,one_smul]

theorem error_at (hv : ContDiff ℝ ∞ v) (x : X)
    (hx : x ∉ F → z x = 0 ∧ D x = 0) :
    ‖(b • v - z) x‖ ≤ ‖(v-z) x‖ ∧
    ‖(classicalGradient (b • v) - D) x‖ ≤ ‖(classicalGradient v - D) x‖ +
      ‖classicalGradient b x‖ * ‖(v-z) x‖ := by
  by_cases he : x ∈ F
  · have hh := hb.fixed he v
    have hg : classicalGradient (b • v) x = classicalGradient v x := by
      rw [classicalGradient,classicalGradient,hh.fderiv_eq]
    simp only [Pi.sub_apply,hh.eq_of_nhds,hg]
    exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
  · obtain ⟨hz,hd⟩ := hx he
    simp only [Pi.sub_apply,Pi.smul_apply',hz,hd,sub_zero,hb.gradient_product hv,norm_smul]
    refine ⟨mul_le_of_le_one_left (norm_nonneg _) (hb.norm_le x),
      (norm_add_le _ _).trans (add_le_add ?_ (correction_norm _ _ _).le)⟩
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb.norm_le x)

theorem errors (hz : MemLp z 6 volume) (hd : MemLp D 2 volume)
    (hs : ∀ᵐ x ∂volume, x ∉ F → z x = 0 ∧ D x = 0)
    (hv : ContDiff ℝ ∞ v) :
    eLpNorm (b • v - z) 6 volume ≤ eLpNorm (v-z) 6 volume ∧
    eLpNorm (classicalGradient (b • v) - D) 2 volume ≤
      eLpNorm (classicalGradient v - D) 2 volume +
      eLpNorm (classicalGradient b) 3 volume * eLpNorm (v-z) 6 volume := by
  let a := fun x => ‖(classicalGradient v - D) x‖
  let c := fun x => ‖classicalGradient b x‖
  let w := fun x => ‖(v-z) x‖
  have ha : AEStronglyMeasurable a volume :=
    ((Sobolev.classicalGradient_continuous (hv.of_le (by simp))).aestronglyMeasurable.sub hd.1).norm
  have hc : AEStronglyMeasurable c volume := hb.mem_gradient.1.norm
  have hw : AEStronglyMeasurable w volume := (hv.continuous.aestronglyMeasurable.sub hz.1).norm
  have he := hs.mono fun x hx => hb.error_at hv x hx
  refine ⟨eLpNorm_mono_ae (he.mono fun _ h => h.1),?_⟩
  haveI : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  refine (le_trans ?_ (eLpNorm_add_le ha (hc.smul hw) (by norm_num : (1:ℝ≥0∞) ≤ 2))).trans ?_
  · apply eLpNorm_mono_ae
    exact he.mono fun x hx => hx.2.trans (Real.le_norm_self ((a + c • w) x))
  · simpa only [a,c,w,eLpNorm_norm] using
      add_le_add (le_refl (eLpNorm a 2 volume))
        (eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) (r := 2) hw hc)

end ChartCutoff
end Curvature.Weighted.Elliptic
