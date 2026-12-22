import Curvature.Initial.RoundCaps
import Curvature.Fourier.Background.MixedIntegral
import Curvature.Sobolev.ThreeSmooth

/-!
# Integrating the angular differential in the spatial second norm

Lemma 62.5 (`st:fm084-1:angular-increment`). Select a unit-speed
arc independently of the spatial point. Use the mixed integral
inequality to pass its length bound to the second norm. The
endpoint functions themselves need not have finite second norm.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial
open Angular (Sphere Space planeAt identifyPlane tangentIncl roundAngle sphereVelocity)
open Coercivity (radial radial_smooth radial_unit)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

namespace AngularIncrement
open AngularChain (d)
open Sobolev (Gradient classicalGradient axis)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Space × Sphere → E} {M : ℝ}

def angular (v : Space × Sphere → E) (w : Sphere) (e : planeAt w) (x : Space) :=
  d (fun z => v (x,z)) w e

def Bound (v : Space × Sphere → E) (M : ℝ) : Prop :=
  ∀ (w : Sphere) (e : planeAt w), ‖e‖ = 1 →
    eLpNorm (angular v w e) 2 volume ≤ ENNReal.ofReal M

variable (hv : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,E) ∞ v)

include hv

theorem along {c : ℝ → Sphere} (hc : ContDiff ℝ ∞ (fun t => (c t).val)) :
    ContDiff ℝ ∞ (fun z : Space × ℝ => v (z.1,c z.2)) := by
  have ht := Angular.sphere_curve_contMDiff (c := c) hc
  exact (hv.comp (contDiff_fst.contMDiff.prodMk (ht.comp contDiff_snd.contMDiff))).contDiff

theorem along_derivative {c : ℝ → Sphere} (hc : ContDiff ℝ ∞ (fun t => (c t).val)) :
    Continuous (fun z : Space × ℝ =>
      angular v (c z.2) (identifyPlane (c z.2) (sphereVelocity c z.2)) z.1) := by
  let G := fun z : Space × ℝ => v (z.1,c z.2)
  have hg : ContDiff ℝ ∞ G := along hv hc
  have hd := (hg.fderiv_right (m := ∞) (by simp)).continuous.clm_apply
    (continuous_const (y := ((0:Space),(1:ℝ))))
  refine hd.congr ?_
  rintro ⟨x,t⟩
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ,E) 1 (fun w => v (x,w)) :=
    (hv.of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))).comp (contMDiff_const.prodMk contMDiff_id)
  have ht := Angular.sphere_curve_contMDiff (c := c) (hc.of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω)))
  have he := ((hg.differentiable (by simp) (x,t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))).deriv
  exact he.symm.trans ((Angular.deriv_comp_sphere ht hf t).trans
    (RoundCaps.differential_eq hf (c t) (sphereVelocity c t)).symm)

variable [FiniteDimensional ℝ E]

theorem angle_bound (hM : 0 ≤ M) (hb : Bound v M) (ν w : Sphere) :
    eLpNorm (fun x => v (x,w) - v (x,ν)) 2 volume ≤ ENNReal.ofReal (M * roundAngle ν w) := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨_,c,_,_,ha,hb',hc,hs,_⟩ := RoundCaps.arc ν w
  let t := roundAngle ν w
  let μ := volume.restrict (Ioc (0:ℝ) t)
  let G : Space × ℝ → E := fun z =>
    angular v (c z.2) (identifyPlane (c z.2) (sphereVelocity c z.2)) z.1
  have ht : 0 ≤ t := (Angular.roundAngle_mem ν w).1
  have hC := Angular.sphere_curve_contMDiff (c := c) (hc.of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω)))
  have he (x : Space) : (∫ r, G (x,r) ∂μ) = v (x,w) - v (x,ν) := by
    have hf : ContMDiff (𝓡 2) 𝓘(ℝ,E) 1 (fun z => v (x,z)) :=
      (hv.of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))).comp (contMDiff_const.prodMk contMDiff_id)
    have hh := Angular.integral_sphere_differential hC hf 0 (roundAngle ν w)
    rw [ha,hb',intervalIntegral.integral_of_le ht] at hh
    refine Eq.trans (integral_congr_ae ?_) hh
    exact .of_forall fun _ => RoundCaps.differential_eq hf _ _
  have hm : Fourier.mixedSize volume μ 2 G ≤ ENNReal.ofReal (M*t) := by
    refine le_trans (b := ∫⁻ _ : ℝ, ENNReal.ofReal M ∂μ) (lintegral_mono fun r => ?_) ?_
    · have h := hb (c r) _ (RoundCaps.velocity_unit hc hs r)
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top] at h
      exact h
    · rw [lintegral_const,show μ univ = ENNReal.ofReal t by
        rw [show μ = volume.restrict (Ioc (0:ℝ) t) from rfl,Measure.restrict_apply_univ,
          Real.volume_Ioc,sub_zero],ENNReal.ofReal_mul hM]
  have hg : AEStronglyMeasurable G (volume.prod μ) :=
    (along_derivative hv hc).aestronglyMeasurable
  obtain ⟨_,_,_,_,_,h₁,h₂,_⟩ := Fourier.mixed_integral
    (by norm_num : (1:ℝ≥0∞) ≤ 2) (by norm_num) hg (hm.trans_lt ENNReal.ofReal_lt_top)
  rw [← funext he]
  exact h₁.trans (h₂.trans hm)

theorem increment (hM : 0 ≤ M) (hb : Bound v M) (ν w : Sphere) :
    eLpNorm (fun x => v (x,w) - v (x,ν)) 2 volume ≤
      ENNReal.ofReal (π/2 * M * ‖w.val - ν.val‖) := by
  refine (angle_bound hv hM hb ν w).trans (ENNReal.ofReal_le_ofReal ?_)
  have he := RoundCaps.dist_le ν w
  rw [Subtype.dist_eq,dist_eq_norm] at he
  exact (mul_le_mul_of_nonneg_left he hM).trans_eq (by ring)

end AngularIncrement
end Curvature.Initial
