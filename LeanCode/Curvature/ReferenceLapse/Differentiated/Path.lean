import Curvature.Elliptic.Space.Approximation
import Curvature.Geometry.GlobalChart.Leaf
import Curvature.ReferenceLapse.Low.Energy
import Curvature.Sobolev.ScalarEnergy

/-!
# The norm derivative of an energy path

For `st:reference-lapse:differentiated:estimates`. If the slices `f(t,·)` represent a path in the
scalar energy space which is differentiable at `t`, one-sided at an endpoint, then the quotients
converge in `L⁶`, almost everywhere along a subsequence, and classically at every point. So the norm
derivative represents `∂ₜf(t,·)`. Its energy gradient is the classical gradient, and both norms pass
to the leaf with the Sobolev constant `S = (4/√3)Λ^(3/2)`.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse
open Harmonic (X volumeMeasure)
open GlobalChart (sobolevFactor)
open MetricWeights (Comparable)
open Sobolev (ScalarEnergy S₃ S₃_pos classicalGradient HasWeakGradient)
open scoped Sobolev.Homogeneous

/-- The norm derivative of an energy path represents the classical one-sided derivative. -/
theorem path_rate {J : Set ℝ} {t : ℝ} (ht : t ∈ J) (hJ : UniqueDiffWithinAt ℝ J t)
    {f : ℝ → X → ℝ} {w : ℝ → ScalarEnergy} (hw : DifferentiableWithinAt ℝ w J t)
    (hv : ∀ s ∈ J, ⇑(ScalarEnergy.value (w s)) =ᵐ[volume] f s)
    (hf : ∀ x, DifferentiableWithinAt ℝ (fun s => f s x) J t) :
    ⇑(ScalarEnergy.value (derivWithin w J t)) =ᵐ[volume]
      fun x => derivWithin (fun s => f s x) J t := by
  haveI : (𝓝[J \ {t}] t).NeBot := accPt_principal_iff_nhdsWithin.mp hJ.accPt
  obtain ⟨r,hr⟩ := exists_seq_tendsto (𝓝[J \ {t}] t)
  have h₁ : HasDerivWithinAt (fun s => ScalarEnergy.value (w s))
      (ScalarEnergy.value (derivWithin w J t)) J t :=
    ScalarEnergy.value.hasFDerivAt.comp_hasDerivWithinAt t hw.hasDerivWithinAt
  have h₂ := (hasDerivWithinAt_iff_tendsto_slope.mp h₁).comp hr
  obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_Lp h₂).exists_seq_tendsto_ae
  have hm : ∀ᶠ j in atTop, r (k j) ∈ J \ {t} :=
    (hr.comp hk.tendsto_atTop).eventually self_mem_nhdsWithin
  have he : ∀ᵐ x ∂(volume : Measure X), ∀ j, r (k j) ∈ J →
      slope (fun s => ScalarEnergy.value (w s)) t (r (k j)) x =
        slope (fun s => f s x) t (r (k j)) := by
    refine ae_all_iff.mpr fun j => ?_
    by_cases hj : r (k j) ∈ J
    · filter_upwards [Lp.coeFn_smul (r (k j) - t)⁻¹ (ScalarEnergy.value (w (r (k j))) -
        ScalarEnergy.value (w t)),Lp.coeFn_sub (ScalarEnergy.value (w (r (k j))))
        (ScalarEnergy.value (w t)),hv _ hj,hv t ht] with x h₁ h₂ h₃ h₄ _
      rw [slope_def_module,h₁,Pi.smul_apply,h₂,Pi.sub_apply,h₃,h₄,slope_def_module]
    · exact .of_forall fun x h => absurd h hj
  filter_upwards [hk',he] with x hx hx'
  have h₃ := ((hasDerivWithinAt_iff_tendsto_slope.mp (hf x).hasDerivWithinAt).comp hr).comp
    hk.tendsto_atTop
  refine tendsto_nhds_unique hx (h₃.congr' ?_)
  filter_upwards [hm] with j hj using (hx' j hj.1).symm

/-- The energy gradient of a smooth representative is its classical gradient. -/
theorem energy_gradient {u : ScalarEnergy} {h : X → ℝ} (hh : ContDiff ℝ ∞ h)
    (hu : ⇑(ScalarEnergy.value u) =ᵐ[volume] h) :
    ⇑(ScalarEnergy.gradient u) =ᵐ[volume] classicalGradient h := by
  have h₁ := (Elliptic.classical_weak_gradient hh).congr_top hu.symm .rfl
  simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using
    (ScalarEnergy.weak u).unique h₁

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {w : M → ℝ} {Λ : ℝ}

local notation "ν" => volumeMeasure hg

/-- A smooth function on a leaf whose chart expression belongs to the energy space. -/
theorem energy_leaf (c : Diffeomorph I I M X ∞) (hΛ : 1 ≤ Λ)
    (hc : Comparable (GlobalChart.metric g c) Λ) (hw : ContMDiff I ℝ₀ ∞ w) {u : ScalarEnergy}
    (hu : ⇑(ScalarEnergy.value u) =ᵐ[volume] w ∘ c.symm) :
    MemLp w 6 ν ∧ MemLp (hg.differentialNorm w) 2 ν ∧
      N ν 6 w ≤ sobolevFactor Λ * N ν 2 (hg.differentialNorm w) ∧
      eLpNorm (classicalGradient (w ∘ c.symm)) 2 volume ≤
        ENNReal.ofReal (Λ ^ (5/4:ℝ)) * eLpNorm (hg.differentialNorm w) 2 ν := by
  have hh : ContDiff ℝ ∞ (w ∘ c.symm) := contMDiff_iff_contDiff.mp (hw.comp c.symm.contMDiff)
  have hd := energy_gradient hh hu
  have m₁ : MemLp (w ∘ c.symm) 6 volume := (Lp.memLp _).ae_eq hu
  have m₂ : MemLp (classicalGradient (w ∘ c.symm)) 2 volume := (Lp.memLp _).ae_eq hd
  have hp := zero_lt_one.trans_le hΛ
  have h₁ := CoordinateDensity.eLpNorm_le hg c.symm b₃ hΛ hc w 6
  have h₂ : eLpNorm (w ∘ c.symm) 6 volume ≤
      ENNReal.ofReal S₃ * eLpNorm (classicalGradient (w ∘ c.symm)) 2 volume := by
    have hb := ENNReal.ofReal_le_ofReal (ScalarEnergy.value_le u)
    rwa [ENNReal.ofReal_mul S₃_pos.le,ofReal_norm,ofReal_norm,Lp.enorm_def,Lp.enorm_def,
      eLpNorm_congr_ae hu,eLpNorm_congr_ae hd] at hb
  have h₃ := CoordinateDensity.gradient_eLpNorm_le hg c.symm b₃ hΛ hc
    (hw.mdifferentiable (by simp)) 2
  have h₄ := CoordinateDensity.differential_eLpNorm_le hg c.symm b₃ hΛ hc
    (hw.mdifferentiable (by simp)) 2
  rw [show CoordinateDensity.differentialLength g w = hg.differentialNorm w from
    funext (GlobalChart.differentialLength_eq hg w)] at h₃ h₄
  have mw : MemLp w 6 ν := ⟨hw.continuous.aestronglyMeasurable,
    h₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top m₁.2)⟩
  have md : MemLp (hg.differentialNorm w) 2 ν :=
    ⟨(hg.continuous_differentialNorm (hw.of_le (by simp))).aestronglyMeasurable,
      h₄.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top m₂.2)⟩
  have hs : eLpNorm w 6 ν ≤ ENNReal.ofReal (sobolevFactor Λ) *
      eLpNorm (hg.differentialNorm w) 2 ν := by
    refine (h₁.trans (mul_le_mul_right (h₂.trans (mul_le_mul_right h₃ _)) _)).trans_eq ?_
    rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by have := S₃_pos; positivity)]
    congr 2
    rw [sobolevFactor,mul_right_comm,← Real.rpow_add hp,mul_comm]
    norm_num
  refine ⟨mw,md,?_,h₃.trans_eq ?_⟩
  · have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top md.2.ne) hs
    have hS : 0 ≤ sobolevFactor Λ := mul_nonneg S₃_pos.le (Real.rpow_nonneg hp.le _)
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hS] at hb
  · congr 3
    norm_num

end Curvature.ReferenceLapse
