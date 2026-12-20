import Curvature.Extension.Classical.Interior.LocalKernel
import Curvature.Extension.Classical.Interior.Shift
import Curvature.Extension.Classical.Interior.Shells
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# One rescaled exterior equation and its two input pieces

The source is integrable on the whole space and square integrable on
the fixed outer shell. No weighted L² control at infinity is assumed.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

def coneInput (χ : Radial.Transition) (R : ℝ) (u : X → SourceValue)
    (a : Radial.Dir) (x : X) := Radial.theta χ a (R • x) • u x

structure System (χ : Radial.Transition) (R E : ℝ) (u : X → SourceValue)
    (v : X → CorrectionValue) : Prop where
  scale : 4 ≤ R
  source : ContDiff ℝ ∞ u
  correction : ContDiff ℝ ∞ v
  integrable : Integrable u
  size : lpNorm u 1 volume + lpNorm u 2 (volume.restrict (shellG : Set X)) ≤ E
  representation : v =ᵐ[volume] shellConvolve (coneInput χ R u)
  positive : Positive (metricValue v) (shellG : Set X)
  equation : EqOn u (nonlinear v) (shellG : Set X)

theorem Shell.stage_shellD (H : Shell) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    H.stage s ⊆ (shellD : Set X) := (H.stage_subset hs).trans H.larger.subset

theorem Shell.stage_closure (H : Shell) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    H.stage s ⊆ closure (shellD : Set X) := (H.stage_shellD hs).trans subset_closure

theorem Shell.stage_shellG (H : Shell) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    H.stage s ⊆ (shellG : Set X) := (H.stage_closure hs).trans closure_shellD_subset

theorem inside_compact {F : Type*} [Zero F] {f : X → F}
    (ht : tsupport f ⊆ (shellG : Set X)) : HasCompactSupport f :=
  (isCompact_closedBall (0 : X) 8).of_isClosed_subset (isClosed_tsupport f)
    (fun _ hx => mem_closedBall_zero_iff.mpr (ht hx).2.le)

theorem memLp_G {F : Type*} [NormedAddCommGroup F] {f : X → F} (h : Continuous f) :
    MemLp f 2 (volume.restrict (shellG : Set X)) :=
  (memLp_compact (isCompact_closedBall (0:X) 8) h).mono_measure
    (Measure.restrict_mono_set _ fun _ hx => mem_closedBall_zero_iff.mpr hx.2.le)

theorem l2_subset {F : Type*} [NormedAddCommGroup F] {f : X → F} {S T : Set X}
    (hf : MemLp f 2 (volume.restrict T)) (h : S ⊆ T) :
    lpNorm f 2 (volume.restrict S) ≤ lpNorm f 2 (volume.restrict T) := by
  have hm := Measure.restrict_mono_set volume h
  rw [← toReal_eLpNorm hf.1, ← toReal_eLpNorm (hf.mono_measure hm).1]
  exact ENNReal.toReal_mono hf.2.ne (eLpNorm_mono_measure _ hm)

variable {χ : Radial.Transition} {R E : ℝ} {u : X → SourceValue} {v : X → CorrectionValue}
    {η : X → ℝ} {S : Set X}

def localized (χ : Radial.Transition) (R : ℝ) (u : X → SourceValue) (η : X → ℝ)
    (a : Radial.Dir) (x : X) := (η x * Radial.theta χ a (R • x)) • u x

theorem localized_support (χ : Radial.Transition) (R : ℝ) (u : X → SourceValue)
    {η : X → ℝ} {S : Set X} (hη : tsupport η ⊆ S) (a : Radial.Dir) :
    tsupport (localized χ R u η a) ⊆ S :=
  (tsupport_smul_subset_left (fun x => η x * Radial.theta χ a (R • x)) u).trans
    (tsupport_mul_subset_left.trans hη)

theorem localized_smooth (χ : Radial.Transition) (R : ℝ)
    (hu : ContDiff ℝ ∞ u) (hη : ContDiff ℝ ∞ η) (a : Radial.Dir) :
    ContDiff ℝ ∞ (localized χ R u η a) := by
  have hh : ContDiff ℝ ∞ (fun x : X => R • x) := by fun_prop
  exact (hη.mul ((Radial.theta_smooth χ a).comp hh)).smul hu

theorem localized_le (χ : Radial.Transition) (R : ℝ) (u : X → SourceValue)
    (hr : ∀ x, η x ∈ Icc (0:ℝ) 1) (a : Radial.Dir) (x : X) :
    ‖localized χ R u η a x‖ ≤ ‖u x‖ := by
  obtain ⟨hl,hu⟩ := Radial.theta_range χ a (R • x)
  rw [localized,norm_smul,Real.norm_of_nonneg (mul_nonneg (hr x).1 hl)]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hr x).2 hl hu)

theorem localized_l2 (χ : Radial.Transition) (R : ℝ) (hu : MemLp u 2 (volume.restrict S))
    (hS : MeasurableSet S) (hs : tsupport η ⊆ S)
    (hr : ∀ x, η x ∈ Icc (0:ℝ) 1) (a : Radial.Dir) :
    lpNorm (localized χ R u η a) 2 volume ≤ lpNorm u 2 (volume.restrict S) := by
  by_cases hm : AEStronglyMeasurable (localized χ R u η a) volume
  · rw [← toReal_eLpNorm hm, ← toReal_eLpNorm hu.1]
    apply ENNReal.toReal_mono hu.2.ne
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS]
    refine eLpNorm_mono fun x => ?_
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact localized_le χ R u hr a x
    have hz : localized χ R u η a x = 0 := by
      by_contra hn
      exact hx (localized_support χ R u hs a (subset_tsupport _ hn))
    rw [hz,norm_zero]
    exact norm_nonneg _
  · rw [lpNorm_of_not_aestronglyMeasurable hm]
    exact lpNorm_nonneg

namespace System

variable (h : System χ R E u v)
include h

theorem nonneg : 0 ≤ E := (add_nonneg lpNorm_nonneg lpNorm_nonneg).trans h.size

theorem source_bound {S : Set X} (hs : S ⊆ (shellG : Set X)) :
    lpNorm u 2 (volume.restrict S) ≤ E :=
  (l2_subset (memLp_G h.source.continuous) hs).trans
    ((le_add_of_nonneg_left lpNorm_nonneg).trans h.size)

theorem localized_integrable (hη : ContDiff ℝ ∞ η) (hr : ∀ x, η x ∈ Icc (0:ℝ) 1)
    (a : Radial.Dir) : Integrable (localized χ R u η a) :=
  h.integrable.mono (localized_smooth χ R h.source hη a).continuous.aestronglyMeasurable
    (Eventually.of_forall (localized_le χ R u hr a))

theorem localized_l1 (hη : ContDiff ℝ ∞ η) (hr : ∀ x, η x ∈ Icc (0:ℝ) 1)
    (a : Radial.Dir) : lpNorm (localized χ R u η a) 1 volume ≤ E := by
  have hi := h.localized_integrable hη hr a
  refine le_trans ?_ ((le_add_of_nonneg_right lpNorm_nonneg).trans h.size)
  rw [lpNorm_one_eq_integral_norm hi.1,lpNorm_one_eq_integral_norm h.integrable.1]
  exact integral_mono hi.norm h.integrable.norm (localized_le χ R u hr a)

theorem split (hη : ContDiff ℝ ∞ η) (hr : ∀ x, η x ∈ Icc (0:ℝ) 1) :
    v =ᵐ[volume] shellConvolve (localized χ R u η) + shellConvolve (localized χ R u (1-η)) := by
  have hη' : ContDiff ℝ ∞ (1-η) := contDiff_const.sub hη
  have hr' (x : X) : (1-η) x ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (hr x).2,sub_le_self _ (hr x).1⟩
  rw [← kernel_add _ _ (localized_smooth _ _ h.source hη) (localized_smooth _ _ h.source hη')
    (h.localized_integrable hη hr) (h.localized_integrable hη' hr')]
  have he : localized χ R u η + localized χ R u (1-η) = coneInput χ R u := by
    funext a x
    simp only [Pi.add_apply,localized,Pi.sub_apply,Pi.one_apply,coneInput,
      ← add_smul,← add_mul,add_sub_cancel,one_mul]
  rw [he]
  exact h.representation

end System

end Curvature.Extension.Classical.Interior
