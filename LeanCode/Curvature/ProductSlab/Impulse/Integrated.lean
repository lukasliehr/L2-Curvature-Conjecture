import Curvature.ProductSlab.Impulse.Tests

/-!
# The wave equation of integrated impulses

Lemma `st:fd161-1:impulse-tests`. The integral Z of the cut paths `χ_sA(·)h(s)` with the cap pairs
`(0,-n(s)F(s))` has position J and velocity W with `∂_tJ = nW` and `□J = F + K₀`. Both identities
are the integrals over the births of the identities for a single path.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology Matrix.Norms.L2Operator

noncomputable section

namespace Curvature.ProductSlab.Impulse.Data

open Angular (Space)
open Restart.Completed (HomOne Graph mulTest mulTest_apply)
open Wave.Normal

variable {S Λ : ℝ} {G : Slab S Λ} {η : Ioc (0:ℝ) 1} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X] (D : Data G η X) {h : ℝ → X}
    {F : HomForcing 0 S}

/-- The cap condition `A(s)h(s) = (0,-n(s)F(s))` at almost every birth s. -/
def Impulses (h : ℝ → X) (F : HomForcing 0 S) : Prop := ∀ᵐ s ∂stripTime 0 S,
  D.A (clamp G.lt s) (h s) = velocityPair η (-(multiply ℂ ℂ (fun x => G.n (s,x)) (F s)))

variable {D} in
theorem Impulses.position (hc : D.Impulses h F) : ∀ᵐ s ∂stripTime 0 S,
    Graph.position (D.A (clamp G.lt s) (h s)) = 0 := by
  filter_upwards [hc] with s hs using (congrArg Graph.position hs).trans (velocityPair_position _)

theorem lapse_test (ψ : 𝓓(openStrip 0 S, ℝ)) (W : ℝ → Space → ℂ) (t : ℝ) :
    level (mulTest (G.smooth_n.mono openStrip_subset) ψ) W t =
      level ψ (fun t x => G.n (t,x) • W t x) t := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  change mulTest (G.smooth_n.mono openStrip_subset) ψ (t,x) • W t x = ψ (t,x) • G.n (t,x) • W t x
  rw [mulTest_apply,smul_smul,mul_comm]

theorem integrated_time (hh : Integrable h (stripTime 0 S)) (hc : D.Impulses h F)
    (ψ : 𝓓(openStrip 0 S, ℝ)) :
    ∫ t, level (∂_{direction (d := 3) 0} ψ : 𝓓(openStrip 0 S, ℝ))
        (graphPosition G.lt.le (cutPath D.A h)) t ∂stripTime 0 S +
      ∫ t, level ψ (fun t x => G.n (t,x) • graphVelocity G.lt.le (cutPath D.A h) t x) t
        ∂stripTime 0 S = 0 := by
  have h₁ := cut_field D.orbits G.lt hh (∂_{direction (d := 3) 0} ψ : 𝓓(openStrip 0 S, ℝ)) .position
  have h₂ := cut_field D.orbits G.lt hh (mulTest (G.smooth_n.mono openStrip_subset) ψ) .velocity
  simp only [lapse_test] at h₂
  refine (congrArg₂ (· + ·) h₁.2 h₂.2).trans ((integral_add h₁.1 h₂.1).symm.trans ?_)
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hc.position,ae_restrict_mem measurableSet_Icc] with s hs hm
  have i₁ := (level_pair (position_curve G.lt.le (D.path (h s))).source
    (∂_{direction (d := 3) 0} ψ : 𝓓(openStrip 0 S, ℝ))).1
  have i₂ := (level_pair (lapse_curve G.toNormalMetric G.lt.le (D.path (h s))).source ψ).1
  have h₀ := D.birth_time_zero (h s) hm ψ hs
  simp only [smul_add] at h₀
  rw [integral_add (mask_integrable i₁ s) (mask_integrable i₂ s)] at h₀
  exact h₀

theorem integrated_box (hh : Integrable h (stripTime 0 S)) (hc : D.Impulses h F)
    (ψ : 𝓓(openStrip 0 S, ℝ)) :
    ∫ t, level (G.flowTest strip_sub (mulTest (G.metricOn strip_sub).smooth_inv_density ψ))
        (graphPosition G.lt.le (cutPath D.A h)) t ∂stripTime 0 S =
      ∫ t, level ψ (fun t => (F t).value) t ∂stripTime 0 S +
        ∫ t, level ψ (fun t => (D.residualIntegral h t).value) t ∂stripTime 0 S := by
  have h₁ := cut_field D.orbits G.lt hh (G.flowTest strip_sub
    (mulTest (G.metricOn strip_sub).smooth_inv_density ψ)) .position
  have h₂ := cut_source ψ (D.residual_integral hh).1
  refine sub_eq_iff_eq_add.mp ?_
  refine (congrArg₂ (· - ·) h₁.2 h₂.2).trans ((integral_sub h₁.1 h₂.1).symm.trans ?_)
  refine integral_congr_ae ?_
  filter_upwards [hc,ae_restrict_mem measurableSet_Icc] with s hs hm
  have i₁ := (level_pair (position_curve G.lt.le (D.path (h s))).source (G.flowTest strip_sub
    (mulTest (G.metricOn strip_sub).smooth_inv_density ψ))).1
  have i₂ := (level_pair (hom_source (D.R (h s))) ψ).1
  have h₀ := D.birth_box (h s) hm ψ hs
  simp only [smul_sub] at h₀
  rw [integral_sub (mask_integrable i₁ s) (mask_integrable i₂ s)] at h₀
  exact h₀

/-- The integrated path solves the wave equation with the source `F + K₀`. -/
theorem integrated_equation (hh : Integrable h (stripTime 0 S)) (hc : D.Impulses h F) :
    WaveEquation G.toNormalMetric (graphPosition G.lt.le (cutPath D.A h))
      (graphVelocity G.lt.le (cutPath D.A h)) fun t => ((F + D.residualIntegral h) t).value where
  time := by
    ext ψ
    change (∂_{direction (d := 3) 0} (stripDist 0 S (graphPosition G.lt.le (cutPath D.A h))) :
      𝓓'(openStrip 0 S, ℂ)) ψ = stripDist 0 S _ ψ
    rw [deriv_apply,map_neg,(level_pair (position_curve G.lt.le (cutPath D.A h)).source _).2,
      (level_pair (lapse_curve G.toNormalMetric G.lt.le (cutPath D.A h)).source ψ).2,
      neg_eq_iff_add_eq_zero]
    exact D.integrated_time hh hc ψ
  box := by
    have H := Source.add (hom_source F) (hom_source (D.residualIntegral h))
    rw [← strip_congr_source H.1 (source_add _ _),H.2]
    ext ψ
    change G.box strip_sub (stripDist 0 S (graphPosition G.lt.le (cutPath D.A h))) ψ =
      stripDist 0 S (fun t => (F t).value) ψ +
        stripDist 0 S (fun t => (D.residualIntegral h t).value) ψ
    rw [NormalMetric.box_apply,(level_pair (position_curve G.lt.le (cutPath D.A h)).source _).2,
      (level_pair (hom_source F) ψ).2,(level_pair (hom_source (D.residualIntegral h)) ψ).2]
    exact D.integrated_box hh hc ψ

/-- For almost every birth the cut path satisfies `∂_t(χ_sPh(s)) = χ_snTPh(s)`. -/
theorem single_cut (hc : D.Impulses h F) : ∀ᵐ s ∂stripTime 0 S,
    (∂_{direction (d := 3) 0} (stripDist 0 S fun t x =>
      mask ℂ s t • graphPosition G.lt.le (D.path (h s)) t x) : 𝓓'(openStrip 0 S, ℂ)) =
    stripDist 0 S fun t x =>
      mask ℂ s t • G.n (t,x) • graphVelocity G.lt.le (D.path (h s)) t x := by
  filter_upwards [hc.position,ae_restrict_mem measurableSet_Icc] with s hs hm
  have c₁ := (position_curve G.lt.le (D.path (h s))).source
  have c₂ := (lapse_curve G.toNormalMetric G.lt.le (D.path (h s))).source
  ext ψ
  change (∂_{direction (d := 3) 0} (stripDist 0 S fun t x =>
    mask ℂ s t • graphPosition G.lt.le (D.path (h s)) t x) : 𝓓'(openStrip 0 S, ℂ)) ψ =
      stripDist 0 S _ ψ
  rw [deriv_apply,map_neg,(level_pair (source_mask c₁ s) _).2,(level_pair (source_mask c₂ s) ψ).2,
    neg_eq_iff_add_eq_zero]
  simp only [level_mask]
  have h₀ := D.birth_time_zero (h s) hm ψ hs
  simp only [smul_add] at h₀
  rw [integral_add (mask_integrable (level_pair c₁ _).1 s)
    (mask_integrable (level_pair c₂ ψ).1 s)] at h₀
  exact h₀

/-- Lemma `st:fd161-1:impulse-tests`. The family h is integrable, that is almost everywhere strongly
measurable with finite norm integral, and has the cap pairs `(0,-n(s)F(s))`. Then `K₀ = ∫χ_sRh(s)ds`
exists with the bound `C_Rη∫‖h‖`, the position J and velocity W of the cut path Z satisfy `TJ = W`
and `□J = F + K₀`, Z vanishes at the first cap, J is the integral of the cut positions on every
cylinder, and almost every single cut satisfies its first equation. -/
theorem impulse_tests (hh : Integrable h (stripTime 0 S)) (hc : D.Impulses h F) :
    (Integrable (fun s => masked ℂ id s (D.R (h s))) (stripTime 0 S) ∧
      D.residualIntegral h = ∫ s, masked ℂ id s (D.R (h s)) ∂stripTime 0 S ∧
      D.src (D.residualIntegral h) ≤ D.C_R * η * ∫ s, ‖h s‖ ∂stripTime 0 S) ∧
    WaveEquation G.toNormalMetric (graphPosition G.lt.le (cutPath D.A h))
      (graphVelocity G.lt.le (cutPath D.A h)) (fun t => ((F + D.residualIntegral h) t).value) ∧
    cutPath D.A h ⟨0,le_rfl,G.lt.le⟩ = 0 ∧
    (∀ L, Integrable (fun s => masked ℂ Prod.fst s (G.restriction L .position (D.path (h s))))
        (stripTime 0 S) ∧
      G.restriction L .position (cutPath D.A h) =
        ∫ s, masked ℂ Prod.fst s (G.restriction L .position (D.path (h s))) ∂stripTime 0 S) ∧
    ∀ᵐ s ∂stripTime 0 S, (∂_{direction (d := 3) 0} (stripDist 0 S fun t x =>
        mask ℂ s t • graphPosition G.lt.le (D.path (h s)) t x) : 𝓓'(openStrip 0 S, ℂ)) =
      stripDist 0 S fun t x =>
        mask ℂ s t • G.n (t,x) • graphVelocity G.lt.le (D.path (h s)) t x :=
  ⟨⟨(D.residual_integral hh).1,rfl,(D.residual_integral hh).2⟩,D.integrated_equation hh hc,
    cutPath_zero D.orbits hh G.lt,fun L => G.restriction_cut L D.orbits hh .position,
    D.single_cut hc⟩

end Curvature.ProductSlab.Impulse.Data
