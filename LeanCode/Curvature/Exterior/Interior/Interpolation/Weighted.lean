import Curvature.Exterior.Interior.Basic
import Curvature.Extension.Ball.Density.Shell

/-!
# Weighted derivatives with compact support

The localized derivatives in `st:fd094-1:schauder-step` have
finite norms without any boundary hypothesis on the derivatives of u.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Interior

open Extension.Ball.Density (D₁ D₂ continuousAt_D₁ continuousAt_D₂)

variable {r s : ℝ} {u : Space → ℝ}

theorem cutoff_mem {E : Type} [NormedAddCommGroup E] {g : Space → E}
    (hr : 0 < r) (hrs : r < s) (hg : ContinuousOn g (O s))
    (hoff : ∀ x, χ r s x = 0 → g x = 0) (q : ℝ≥0∞) :
    MemLp g q (μ s) := by
  obtain ⟨_,hk,ht,_⟩ := radial_cutoff (Or.inr rfl) (0:Space) hr hrs
  have he (x : Space) (hx : x ∉ tsupport (χ r s)) : g x = 0 :=
    hoff x (image_eq_zero_of_notMem_tsupport hx)
  have hc : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport (χ r s)
    · exact hg.continuousAt (isOpen_ball.mem_nhds (ht hx))
    · exact (continuousAt_const (y := (0 : E))).congr
        ((isClosed_tsupport _).isOpen_compl.eventually_mem hx |>.mono fun y hy => (he y hy).symm)
  exact (hc.memLp_of_hasCompactSupport
    (HasCompactSupport.intro (K := tsupport (χ r s)) hk he)).mono_measure Measure.restrict_le_self

theorem weighted_mem (hr : 0 < r) (hrs : r < s) (hu : ContDiffOn ℝ ∞ u (O s))
    (q : ℝ≥0∞) :
    MemLp (fun x => χ r s x • D₁ u x) q (μ s) ∧
    MemLp (fun x => χ r s x ^ 2 • D₂ u x) q (μ s) := by
  have hχ : Continuous (χ r s) := (RadialCutoff.smooth _ hr hrs).continuous
  have hd : ContinuousOn (D₁ u) (O s) := fun _ hx =>
    (continuousAt_D₁ (hu.contDiffAt (isOpen_ball.mem_nhds hx))).continuousWithinAt
  have hh : ContinuousOn (D₂ u) (O s) := fun _ hx =>
    (continuousAt_D₂ (hu.contDiffAt (isOpen_ball.mem_nhds hx))).continuousWithinAt
  exact ⟨cutoff_mem hr hrs (hχ.continuousOn.smul hd) (fun _ hx => by simp [hx]) q,
    cutoff_mem hr hrs ((hχ.pow 2).continuousOn.smul hh) (fun _ hx => by simp [hx]) q⟩

end Curvature.Exterior.Interior
