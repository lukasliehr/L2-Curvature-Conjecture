import Curvature.Weighted.GeometricOps.Integrability

/-!
# Weak scalar equations in coordinates

Definition `st:weighted-elliptic-a:geometric-ops`. The pointwise
coefficients are smooth only on the chart. The integral identity
depends only on the three local equivalence classes and restricts
to any smaller open set.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Geometric
open RicciCoordinates (Mat density)

variable {Ω W : Region} {g : X → Mat 3} {V f u V' f' u' : X → ℝ}

theorem Metric.ae_iff (hg : Metric Ω g) {P : X → Prop} :
    (∀ᵐ x ∂measure Ω g, P x) ↔ ∀ᵐ x ∂vol Ω, P x := by
  rw [measure,ae_withDensity_iff' hg.weight_measurable]
  refine ⟨fun h => ?_,fun h => h.mono fun _ hx _ => hx⟩
  filter_upwards [h,ae_restrict_mem Ω.isOpen.measurableSet] with x hx hΩ
  exact hx (ENNReal.ofReal_pos.mpr (hg.one.density_pos hΩ)).ne'

theorem WeakSolution.integrable (h : WeakSolution Ω g V f u) (φ : 𝓓(Ω,ℝ)) :
    Integrable (integrand Ω g V f u φ) (measure Ω g) :=
  h.metric.integrable_test h.potential h.source h.regular φ

theorem WeakSolution.split (h : WeakSolution Ω g V f u) (φ : 𝓓(Ω,ℝ)) :
    (∫ x, pair g x (gradient Ω u x) (differential φ x) ∂measure Ω g) +
      (∫ x, V x * u x * φ x ∂measure Ω g) = ∫ x, f x * φ x ∂measure Ω g := by
  have ha := h.metric.pair_integrable h.regular φ
  have hb := h.metric.potential_integrable h.potential h.regular φ
  have hc := h.metric.source_integrable h.source φ
  apply sub_eq_zero.mp
  rw [← integral_add ha hb]
  exact (integral_sub (ha.add hb) hc).symm.trans (h.equation φ)

theorem WeakSolution.congr (h : WeakSolution Ω g V f u)
    (hV : V =ᵐ[vol Ω] V') (hf : f =ᵐ[vol Ω] f') (hu : u =ᵐ[vol Ω] u') :
    WeakSolution Ω g V' f' u' := by
  refine ⟨h.metric,fun K hk hc => (h.potential K hk hc).ae_eq
    (hV.filter_mono (ae_mono (Measure.restrict_mono_set _ hk))),
    h.source.congr hf,h.regular.congr hu,fun φ => ?_⟩
  refine (integral_congr_ae (h.metric.ae_iff.mpr ?_)).trans (h.equation φ)
  filter_upwards [hV,hf,hu,gradient_congr h.regular hu] with x h₁ h₂ h₃ hd
  rw [integrand,integrand,h₁,h₂,h₃,hd]

theorem integrand_zero (g : X → Mat 3) (V f u : X → ℝ) (φ : 𝓓(Ω,ℝ))
    {x : X} (hx : x ∉ tsupport φ) : integrand Ω g V f u φ x = 0 := by
  simp [integrand,pair,differential_zero hx,image_eq_zero_of_notMem_tsupport hx]

theorem WeakSolution.restrict (h : WeakSolution Ω g V f u) (hw : W ≤ Ω) :
    WeakSolution W g V f u := by
  have hw' : (W : Set X) ⊆ Ω := hw
  have hg : Metric W g := ⟨h.metric.smooth.mono hw',fun x hx => h.metric.positive x (hw' hx)⟩
  have hu := h.regular.restrict hw
  refine ⟨hg,fun K hk => h.potential K (hk.trans hw'),h.source.restrict hw,hu,fun φ => ?_⟩
  have hd : gradient W u =ᵐ[vol W] gradient Ω u :=
    hu.gradient_unique ⟨hu.localL2.locallyIntegrable,fun i => (h.regular.first_weak i).restrict hw⟩
  let ψ := Sobolev.enlargeTest hw φ
  have ht := h.equation ψ
  rw [h.metric.integral] at ht
  rw [hg.integral]
  refine Eq.trans ?_ ht
  have hh : (fun x => density g x * integrand W g V f u φ x) =ᵐ[vol W]
      fun x => density g x * integrand Ω g V f u ψ x := by
    filter_upwards [hd] with x hx
    rw [integrand,integrand,hx]
    rfl
  refine (integral_congr_ae hh).trans ?_
  have hz (x : X) (hx : x ∉ W) : density g x * integrand Ω g V f u ψ x = 0 :=
    mul_eq_zero_of_right _ (integrand_zero g V f u ψ (fun hs => hx (φ.tsupport_subset hs)))
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hz).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set X))
      (fun x hx => hz x (mt (@hw' x) hx))).symm

end Curvature.Weighted.Geometric
