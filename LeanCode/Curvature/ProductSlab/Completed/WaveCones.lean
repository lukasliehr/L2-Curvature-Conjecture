import Curvature.ProductSlab.Completed.ForcingCurves

/-!
# Cone comparison of the completed waves

Theorem `st:restart:completed-wave:evolution` (3), the comparison on relative cones. Two completed
waves, in the same class or in different classes, with equal sources in the open cone and equal
pairs on its base ball agree in distributions in the open cone and on every slice. The same holds
for a completed wave and a classical solution which is smooth on the cone up to its caps. Both time
directions `q = ε(t-s)` are included. The paths of both classes enter through `energy_cauchy` and
`graph_cauchy`.
-/

open Filter Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.ProductSlab

open Angular (Space)
open Restart.Completed (ofFunction)
open Wave (cone)
open Wave.Normal

variable {a b s ε l R c Λ : ℝ} {x₀ : Space} {N : NormalMetric a b Λ} {η η' : Ioc (0:ℝ) 1}
  {φ φ₁ φ₂ W W₁ W₂ F F₁ F₂ : ℝ → Space → ℂ}

/-- The cone comparison for two completed waves of either class. -/
theorem wave_cone (z₁ : CauchyPath a b η φ₁ W₁) (z₂ : CauchyPath a b η' φ₂ W₂)
    (e₁ : WaveEquation N φ₁ W₁ F₁) (e₂ : WaveEquation N φ₂ W₂ F₂) (h : TimeMap 0 l a b s ε)
    (hc : 0 < c) (hs : ∀ p ∈ cone l R c x₀, ∀ w : Space, ‖w‖ = 1 →
      N.n (tau s ε p) * √(w.ofLp ⬝ᵥ (N.g (tau s ε p))⁻¹ *ᵥ w.ofLp) ≤ c)
    (hF : pullDist h.sign (cone_to_strip (R := R) (c := c) (x₀ := x₀) h) (stripDist a b F₁) =
      pullDist h.sign (cone_to_strip h) (stripDist a b F₂))
    (hφ : φ₁ s =ᵐ[volume.restrict (ball x₀ R)] φ₂ s)
    (hW : W₁ s =ᵐ[volume.restrict (ball x₀ R)] W₂ s) :
    pullDist h.sign (cone_to_strip (R := R) (c := c) (x₀ := x₀) h) (stripDist a b φ₁) =
      pullDist h.sign (cone_to_strip h) (stripDist a b φ₂) ∧
    ∀ q ∈ Icc 0 l,
      φ₁ (s + ε * q) =ᵐ[volume.restrict (coneSlice l R c x₀ q)] φ₂ (s + ε * q) ∧
      W₁ (s + ε * q) =ᵐ[volume.restrict (coneSlice l R c x₀ q)] W₂ (s + ε * q) :=
  ((z₁.waveCurve e₁.time).coneData h R c x₀).unique ((z₂.waveCurve e₂.time).coneData h R c x₀) hc hs
    (by rw [N.pull_box h strip_sub,N.pull_box h strip_sub,e₁.box,e₂.box,hF]) hφ hW

/-- The cone comparison for a completed wave of either class and a local classical solution U, which
is smooth on the relative cone up to its caps. -/
theorem wave_cone_classical (z : CauchyPath a b η φ W) (e : WaveEquation N φ W F)
    (h : TimeMap 0 l a b s ε) (hc : 0 < c) (hs : ∀ p ∈ cone l R c x₀, ∀ w : Space, ‖w‖ = 1 →
      N.n (tau s ε p) * √(w.ofLp ⬝ᵥ (N.g (tau s ε p))⁻¹ *ᵥ w.ofLp) ≤ c) {U : ℝ × Space → ℂ}
    (hU : ContDiffOn ℝ ∞ (fun q => U (tau s ε q)) (cone l R c x₀))
    (hF : pullDist h.sign (cone_to_strip h) (stripDist a b F) =
      ofFunction volume (coneInterior l R c x₀) ((N.pull h).wave fun q => U (tau s ε q)))
    (hφ : φ s =ᵐ[volume.restrict (ball x₀ R)] fun x => U (s,x))
    (hW : W s =ᵐ[volume.restrict (ball x₀ R)] coneVelocity N l s ε U s) :
    pullDist h.sign (cone_to_strip h) (stripDist a b φ) =
      ofFunction volume (coneInterior l R c x₀) (fun q => U (tau s ε q)) ∧
    ∀ q ∈ Icc 0 l,
      φ (s + ε * q) =ᵐ[volume.restrict (coneSlice l R c x₀ q)] (fun x => U (s + ε * q,x)) ∧
      W (s + ε * q) =ᵐ[volume.restrict (coneSlice l R c x₀ q)]
        coneVelocity N l s ε U (s + ε * q) := by
  obtain ⟨h₁,h₂⟩ := classical_coneData N h hU
  exact ((z.waveCurve e.time).coneData h R c x₀).unique h₁ hc hs
    (by rw [N.pull_box h strip_sub,e.box,hF,h₂]) hφ hW

end Curvature.ProductSlab
