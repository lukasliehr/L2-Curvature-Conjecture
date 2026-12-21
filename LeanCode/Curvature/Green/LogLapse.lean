import Curvature.Green.LogLapse.Chart
import Curvature.Green.LogLapse.Bochner
import Curvature.Green.LogLapse.Local.Point
import Curvature.Green.LogLapse.Comparison

/-!
# Local estimates for the logarithmic lapse

Lemma 120.4 (`st:global-maximal:lapse-W2`). The quarter radius and
the single coefficient depend only on the curvature bound and volume
radius lower bound. Every harmonic chart at this radius gives the
local energy estimate, and every centre gives the pointwise estimate.
No positive lower bound for the lapse is used beyond strict positivity.
-/

open Filter MeasureTheory Set TopologicalSpace Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.LogLapse

open Harmonic (X volumeMeasure laplacian IsHarmonicChart physicalRadius)
open Harmonic.LimitNotation (ε₁ ε₁_pos)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {k : Tensor.Field X M 0 2} {n w : M → ℝ} {K₀ v ρ A : ℝ} {p : M}
    {χ : OpenPartialHomeomorph M X}

theorem chart_at (hv : 0 < v) (hc : hg.LengthComplete)
    (hvol : ENNReal.ofReal v ≤ volumeRadius hg 1) (h : Input hg k (11*K₀)) (p : M) :
    (∃ χ, IsHarmonicChart hg p (4 * logRadius K₀ hv) ε₁ χ) ∧
      IsCompact (Harmonic.closedBall hg p (4 * logRadius K₀ hv)) := by
  have hr : Harmonic.ricciSize hg univ ≤ ENNReal.ofReal (11*K₀) := by
    rw [← hg.tensorL2_ricci]
    exact h.ricci
  have he : ε₁ ∈ Ioc (0:ℝ) ε₁ := ⟨ε₁_pos,le_rfl⟩
  rw [show 4 * logRadius K₀ hv = physicalRadius (11*K₀) hv he by unfold logRadius; ring]
  exact Harmonic.physical_chart hg h.nonneg hv he hc hvol hr p

theorem bounds_on_chart (h : Input hg k A) (hw : Pointwise hg k w)
    (hρ : 0 < ρ) (hχ : IsHarmonicChart hg p (4*ρ) ε₁ χ)
    (hc : IsCompact (Harmonic.closedBall hg p (4*ρ))) :
    LocalBounds hg k w (domain χ ρ) A (chartCost ρ) := by
  have hC := zero_le_one.trans (one_le_chartCost ρ)
  have hvol := volume_le hρ hχ hc
  have hi := domain_mono χ (by linarith : ρ ≤ 2*ρ)
  obtain ⟨_,hb⟩ := outer_cutoff hρ hχ hc
  obtain ⟨hP,hz⟩ := local_energy h hw hC hvol hi hb
  exact ⟨h,hw,(measure_mono hi).trans hvol,sobolev hρ hχ hc,hP,hz⟩

variable (hK : 0 ≤ K₀) (hv : 0 < v) (hc : hg.LengthComplete)
    (hvol : ENNReal.ofReal v ≤ volumeRadius hg 1)
    (hk : Tensor.RegularOn Initial.basis ∞ k univ)
    (hs : eLpNorm (dK hg k) 2 (volumeMeasure hg) + eLpNorm (K hg k) 4 (volumeMeasure hg)^2 +
      eLpNorm (R hg) 2 (volumeMeasure hg) ≤ ENNReal.ofReal (11*K₀))
    (hn : ContMDiff I 𝓘(ℝ) ∞ n) (hp : ∀ x, 0 < n x)
    (he : ∀ x, laplacian hg n x = V hg k x * n x)

include hK hc hvol hk hs hn hp he

theorem pointwise_bound (p : M) :
    hg.differentialNorm (Real.log ∘ n) p ≤ lapseCost K₀ hv := by
  have h := input_of_sum hg (by positivity) hk hs
  have hρ := logRadius_pos K₀ hv
  obtain ⟨⟨χ,hχ⟩,hcomp⟩ := chart_at hg hv hc hvol h p
  have hL := bounds_on_chart hg h (pointwise hg hk hn hp he) hρ hχ hcomp
  obtain ⟨_,hb⟩ := inner_cutoff hρ hχ hcomp
  have hp' := center_mem hρ hχ
  have hU := domain_mono χ (half_le_self hρ.le) hp'
  exact (hL.center_bound hb hU hp').trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The three estimates use the same coefficient for all points and
all harmonic charts with the prescribed tolerance. -/
theorem lapse_W2 :
    let ρ := logRadius K₀ hv
    let B := lapseCost K₀ hv
    let w := Real.log ∘ n
    0 < ρ ∧ 1 ≤ B ∧ ∀ p : M,
      (∃ χ, IsHarmonicChart hg p (4*ρ) ε₁ χ) ∧
      (∀ χ, IsHarmonicChart hg p (4*ρ) ε₁ χ →
        let μ := (volumeMeasure hg).restrict (domain χ ρ)
        eLpNorm (P hg w) 2 μ + eLpNorm (z hg w) 4 μ ^ 2 ≤ ENNReal.ofReal B) ∧
      (⨆ x ∈ hg.spatialBall p (ρ/8), n x) ≤
        Real.exp (B * ρ/4) * (⨅ x : hg.spatialBall p (ρ/8), n x.val) ∧
      hg.differentialNorm w p ≤ B := by
  intro ρ B w
  have hρ := logRadius_pos K₀ hv
  have hB := one_le_lapseCost K₀ hv
  have h := input_of_sum hg (by positivity) hk hs
  have hd := pointwise_bound hg hK hv hc hvol hk hs hn hp he
  refine ⟨hρ,hB,fun p => ?_⟩
  obtain ⟨hχ,hcomp⟩ := chart_at hg hv hc hvol h p
  refine ⟨hχ,?_,comparison hg hn hp (zero_le_one.trans hB) hρ hd p,hd p⟩
  intro χ hχ μ
  have hL := bounds_on_chart hg h (pointwise hg hk hn hp he) hρ hχ hcomp
  refine (add_le_add hL.hessian hL.four).trans ?_
  rw [← ENNReal.ofReal_add (energyCost_nonneg _ _) (energyCost_nonneg _ _),← two_mul]
  exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))

end Curvature.Green.LogLapse
