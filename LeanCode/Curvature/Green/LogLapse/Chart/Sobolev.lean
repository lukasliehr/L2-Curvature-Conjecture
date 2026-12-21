import Curvature.Green.LogLapse.Chart.Cost
import Curvature.Green.LogLapse.Chart.Extension
import Curvature.Green.Energy.Chain
import Curvature.Green.Comparison

/-!
# The Sobolev inequality on the smaller open chart

Step 2 of `st:global-maximal:lapse-W2`. A compact smooth scalar test
on the restricted manifold extends by zero to all of Euclidean space.
The two norm comparisons give exactly the powers 1/4 and 5/4.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.LogLapse
open Harmonic (X IsHarmonicChart volumeMeasure)
open Harmonic.LimitNotation (ε₁)
open Hilbert.ManifoldEnergy (tests smooth compact SobolevBound)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    {χ : OpenPartialHomeomorph M X}

/-- The gradient array of any local representative agrees with the
Cartesian entries of the geometric differential. -/
theorem gradient_entries (hχ : χ ∈ maximalAtlas I ∞ M) {u : M → ℝ}
    (hu : ContMDiff I R ∞ u) {v : X → ℝ} {y : X} (hy : y ∈ χ.target)
    (he : v =ᶠ[𝓝 y] u ∘ χ.symm) :
    classicalGradient v y = Green.entries χ (mvfderiv I u) y := by
  have hc := mfderiv_comp y (hu.mdifferentiable (by simp) (χ.symm y))
    ((contMDiffAt_symm_of_mem_maximalAtlas hχ hy).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hc
  rw [classicalGradient,he.fderiv_eq,hc]
  rfl

private theorem euclidean_test (hχ : χ ∈ maximalAtlas I ∞ M)
    (hs : χ.source = univ) (t : tests M) :
    eLpNorm (t.val ∘ χ.symm) 6 (volume.restrict χ.target) ≤
      ENNReal.ofReal Sobolev.S₃ *
        eLpNorm (Green.entries χ (mvfderiv I t.val)) 2 (volume.restrict χ.target) := by
  let v := χ.target.indicator (t.val ∘ χ.symm)
  obtain ⟨hv,hk,hv'⟩ := extend_chart χ.symm (contMDiffOn_symm_of_mem_maximalAtlas hχ)
    (smooth t) (compact t) (show tsupport t.val ⊆ χ.source by rw [hs]; exact subset_univ _)
  have ht : tsupport v ⊆ χ.target := hv'.trans (image_subset_iff.mpr fun x _ =>
    χ.map_source (show x ∈ χ.source by rw [hs]; trivial))
  have hd : Function.support (classicalGradient v) ⊆ χ.target := by
    refine Function.support_subset_iff'.mpr fun y hy => ?_
    have he := fderiv_of_notMem_tsupport (𝕜 := ℝ) (show y ∉ tsupport v from mt (@ht y) hy)
    ext i
    simp [classicalGradient,he]
  have he : classicalGradient v =ᵐ[volume.restrict χ.target] Green.entries χ (mvfderiv I t.val) := by
    filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with y hy
    exact gradient_entries hχ (smooth t) hy
      ((χ.open_target.eventually_mem hy).mono fun _ hz => indicator_of_mem hz _)
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict χ.open_target.measurableSet,
    ← eLpNorm_congr_ae he,eLpNorm_restrict_eq_of_support_subset hd]
  exact Sobolev.sobolev_three_smooth (contMDiff_iff_contDiff.mp hv |>.of_le (by simp)) hk

variable [T2Space M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

theorem chart_sobolev (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hs : χ.source = univ) (hc : Green.Comparison g χ univ chartScale) :
    SobolevBound hg sobolevCost := by
  have hl := zero_lt_one.trans_le one_le_chartScale
  have hn := Sobolev.S₃_pos
  refine ⟨by unfold sobolevCost; positivity,fun t => ?_⟩
  have hm := (MeasurableSet.univ : MeasurableSet (univ : Set M)).nullMeasurableSet
    (μ := volumeMeasure hg)
  have hf := (hc.scalar hg hχ hm t.val 6).1
  have hd := (hc.covector_l2 hg hχ hm (mvfderiv I t.val)).2
  have he : χ '' univ = χ.target := by rw [← hs,χ.image_source_eq_target]
  rw [Measure.restrict_univ,he,show 3 / (2 * (6 : ℝ≥0∞).toReal) = 1/4 by norm_num] at hf
  rw [Measure.restrict_univ,he] at hd
  have heq : chartScale ^ (1/4:ℝ) * (Sobolev.S₃ * chartScale ^ (5/4:ℝ)) = sobolevCost := by
    rw [mul_left_comm,← Real.rpow_add hl,show (1/4:ℝ)+5/4=3/2 by norm_num,mul_comm]
    rfl
  have hb : eLpNorm t.val 6 (volumeMeasure hg) ≤ ENNReal.ofReal sobolevCost *
      eLpNorm (covectorLength g (mvfderiv I t.val)) 2 (volumeMeasure hg) := by
    refine (hf.trans (mul_le_mul_right ((euclidean_test hχ hs t).trans
      (mul_le_mul_right hd _)) _)).trans_eq ?_
    rw [← heq,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hn.le,mul_assoc,mul_assoc]
  have hfin := (Green.Energy.test_mem t hg).2.ne
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by unfold sobolevCost; positivity)] at hh
  have hv : covectorLength g (mvfderiv I t.val) =
      fun x => Real.sqrt (g x (gradient I g t.val x) (gradient I g t.val x)) :=
    funext (Green.covectorLength_eq hg _)
  rw [hv] at hh
  exact hh

/-- The factor on the restricted manifold is Λ^(3/2) S₃. -/
theorem sobolev_exact {p : M} {ρ : ℝ} (hρ : 0 < ρ) (hχ : IsHarmonicChart hg p (4*ρ) ε₁ χ)
    (hK : IsCompact (Harmonic.closedBall hg p (4*ρ))) :
    SobolevBound (Harmonic.restrict_riemannian hg (domain χ ρ)) sobolevCost := by
  obtain ⟨ξ,ha,hs,_,hc⟩ := restricted_chart hρ hχ hK
  exact chart_sobolev (Harmonic.restrict_riemannian hg (domain χ ρ)) ha hs hc

theorem sobolev {p : M} {ρ : ℝ} (hρ : 0 < ρ) (hχ : IsHarmonicChart hg p (4*ρ) ε₁ χ)
    (hK : IsCompact (Harmonic.closedBall hg p (4*ρ))) :
    SobolevBound (Harmonic.restrict_riemannian hg (domain χ ρ)) (chartCost ρ) := by
  have H := sobolev_exact hρ hχ hK
  exact ⟨H.1.trans (sobolevCost_le ρ),fun t => (H.2 t).trans
    (mul_le_mul_of_nonneg_right (sobolevCost_le ρ) ENNReal.toReal_nonneg)⟩

end Curvature.Green.LogLapse
