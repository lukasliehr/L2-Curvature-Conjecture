import Curvature.FIO.Oscillation.Kernel
import Curvature.FIO.Oscillation.Parts
import Curvature.FIO.Branch.Smooth

/-!
# Measurability of the scalar Gram kernel

For `fio:oscillation`, the compact amplitude dominates all frequencies.
Continuity on the punctured set suffices for the Borel statement after
setting the Gram kernel to zero on the two axes.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Branch.Data
open Initial.PhaseExponential (e)
open Initial.Differentiate (normalization)

variable (d : Data) (χ : X → ℝ)

open Oscillation (smooth_e norm_e)

section
variable (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (σ : Sign) (N : Scale)
include hχ hk

theorem gram_integrable (ξ ζ : X) :
    Integrable (fun x => (χ x : ℂ) * (e (d.Φ σ N x ξ - d.Φ σ N x ζ) -
      e ⟪x,ξ-ζ⟫)) volume := by
  have hc := (d.smooth_x σ N ξ).continuous.sub (d.smooth_x σ N ζ).continuous
  have ht := Complex.continuous_ofReal.comp hχ.continuous
  have hu : Continuous (fun x : X => ⟪x,ξ-ζ⟫) := continuous_id.inner continuous_const
  exact (ht.mul ((smooth_e.continuous.comp hc).sub (smooth_e.continuous.comp hu))
    ).integrable_of_hasCompactSupport ((hk.comp_left Complex.ofReal_zero).mul_right)

theorem gram_continuousOn :
    ContinuousOn (fun z : X × X => d.gram χ σ N z.1 z.2)
      (({0}ᶜ : Set X) ×ˢ ({0}ᶜ : Set X)) := by
  let D := ({0}ᶜ : Set X) ×ˢ ({0}ᶜ : Set X)
  let A (z : X × X) (x : X) := (χ x : ℂ) * (e (d.Φ σ N x z.1 - d.Φ σ N x z.2) -
    e ⟪x,z.1-z.2⟫)
  have he : ContinuousOn (fun z => ∫ x, A z x) D := by
    refine continuousOn_of_dominated (F := A)
      (fun z _ => (d.gram_integrable χ hχ hk σ N z.1 z.2).1) ?_
      ((hχ.continuous.integrable_of_hasCompactSupport hk).norm.mul_const 2) ?_
    · intro z _
      refine .of_forall fun x => ?_
      dsimp only [A]
      rw [norm_mul,Complex.norm_real]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans ?_) (norm_nonneg _)
      rw [norm_e,norm_e]
      norm_num
    · refine .of_forall fun x => ?_
      have hc := (d.smooth_ξ σ N x).continuousOn
      have hh : ContinuousOn (fun z : X × X => d.Φ σ N x z.1 - d.Φ σ N x z.2) D :=
        (hc.comp continuous_fst.continuousOn (fun _ hz => hz.1)).sub
          (hc.comp continuous_snd.continuousOn (fun _ hz => hz.2))
      have ht : Continuous (fun z : X × X => ⟪x,z.1-z.2⟫) :=
        continuous_const.inner (continuous_fst.sub continuous_snd)
      exact continuousOn_const.mul ((smooth_e.continuous.comp_continuousOn hh).sub
        (smooth_e.continuous.comp ht).continuousOn)
  exact (continuousOn_const.mul he).congr fun z hz => d.gram_eq χ σ N hz.1 hz.2

theorem gram_measurable : Measurable (fun z : X × X => d.gram χ σ N z.1 z.2) := by
  classical
  let D := ({0}ᶜ : Set X) ×ˢ ({0}ᶜ : Set X)
  have hm : MeasurableSet D := (measurableSet_singleton _).compl.prod (measurableSet_singleton _).compl
  have he : D.piecewise (fun z => d.gram χ σ N z.1 z.2) 0 =
      (fun z => d.gram χ σ N z.1 z.2) := by
    funext z
    by_cases hz : z ∈ D
    · exact piecewise_eq_of_mem _ _ _ hz
    rw [piecewise_eq_of_notMem _ _ _ hz,Pi.zero_apply]
    have h : z.1 = 0 ∨ z.2 = 0 := by
      by_contra! h
      exact hz ⟨h.1,h.2⟩
    exact (if_pos h).symm
  rw [← he]
  exact (d.gram_continuousOn χ hχ hk σ N).measurable_piecewise continuousOn_const hm

end

variable (σ : Sign) (N : Scale) {u : X → ℂ}
    (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u)
include hu hk

theorem test_continuousOn :
    ContinuousOn (d.testIntegral σ N u) ({0}ᶜ : Set X) := by
  refine continuousOn_of_dominated
    (F := fun ξ x => e (d.Φ σ N x ξ) * star (u x))
    (fun ξ _ => ((smooth_e.continuous.comp (d.smooth_x σ N ξ).continuous).mul
      hu.continuous.star).aestronglyMeasurable) ?_
    (hu.continuous.integrable_of_hasCompactSupport hk).norm ?_
  · intro ξ _
    exact .of_forall fun x => by rw [norm_mul,norm_e,one_mul,norm_star]
  exact .of_forall fun x =>
    (smooth_e.continuous.comp_continuousOn (d.smooth_ξ σ N x).continuousOn).mul continuousOn_const

theorem test_measurable : Measurable (d.testIntegral σ N u) :=
  measurable_of_continuousOn_compl_singleton 0 (d.test_continuousOn σ N hu hk)

end Curvature.FIO.Branch.Data
