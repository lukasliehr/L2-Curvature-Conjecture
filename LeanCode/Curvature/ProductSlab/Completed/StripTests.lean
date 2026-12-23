import Curvature.ProductSlab.Completed.VolumeForcing
import Curvature.ProductSlab.MasslessEnergy
import Curvature.Coulomb.Window.SmoothCap

/-!
# Tests from functions on the closed strip (start of `st:fd160-1:compact-estimates`)

A function which is smooth on the closed strip and supported in a fixed ball is a test on the full
window, by the smooth extension across the time faces. The energy theorem therefore holds on the
whole window of a chart, without interior cuts and monotone limits.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (Test differentialSupport)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {W : Window S}

/-- A real function, smooth on the closed strip and supported in a fixed ball, is a test. -/
theorem strip_test {f : ℝ × Space → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc W.a W.b ×ˢ univ)) {R : ℝ}
    (hR : ∀ t ∈ Icc W.a W.b, ∀ x, R < ‖x‖ → f (t,x) = 0) :
    Test A (f ∘ incl : W.J × Space → ℝ) := by
  refine ⟨smooth_scalar fun z hz => Coulomb.Window.Cap.germ W.lt isOpen_univ hf hz,?_⟩
  refine (cylinder_compact W R).of_isClosed_subset isClosed_closure
    (closure_minimal (fun q hq => by_contra fun h => hq ?_) (cylinder_compact W R).isClosed)
  have ho : {p : W.J × Space | R < ‖p.2‖} ∈ 𝓝 q :=
    (isOpen_lt continuous_const continuous_snd.norm).mem_nhds (show R < ‖q.2‖ from not_le.mp h)
  have he : (f ∘ incl : W.J × Space → ℝ) =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [ho] with p hp using hR _ p.1.2 _ hp
  have h₀ : mvfderiv A (f ∘ incl : W.J × Space → ℝ) q = mvfderiv A (fun _ => (0:ℝ)) q := by
    unfold mvfderiv
    exact he.mfderiv_eq
  rw [h₀]
  unfold mvfderiv
  exact mfderiv_const

/-- The complex version. -/
theorem strip_tests {f : ℝ × Space → ℂ} (hf : ContDiffOn ℝ ∞ f (Icc W.a W.b ×ˢ univ)) {R : ℝ}
    (hR : ∀ t ∈ Icc W.a W.b, ∀ x, R < ‖x‖ → f (t,x) = 0) :
    Tests A (f ∘ incl : W.J × Space → ℂ) :=
  ⟨strip_test (f := fun z => (f z).re) (Complex.reCLM.contDiff.comp_contDiffOn hf)
      fun t ht x hx => by rw [hR t ht x hx,Complex.zero_re],
    strip_test (f := fun z => (f z).im) (Complex.imCLM.contDiff.comp_contDiffOn hf)
      fun t ht x hx => by rw [hR t ht x hx,Complex.zero_im]⟩

/-- The energy theorem on the full window of a chart, without interior cuts. -/
theorem CommonChart.energy {D : Data S} {Λ K ε M η : ℝ} (hc : CommonChart D W Λ K ε M η)
    {φ : W.J × Space → ℂ} (hφ : Tests A φ) :
    FiniteNorms D W φ ∧ (∀ s, EnergyBounds D W (chartConstant K) η φ s) ∧
      (∀ t, 2⁻¹ * D.hessNorm W φ t ≤ D.secondNorm W φ t ∧
        D.secondNorm W φ t ≤ 2 * D.hessNorm W φ t) ∧
      D.BF W φ ≤ ENNReal.ofReal √(2 * (W.b - W.a)) * D.JF W φ :=
  (massless_energy ℂ D W hc.cut hc.balance.balance hc.sections hc.sobolev hc.eps_nonneg
    hc.one_le_M hc.coefficients ((max_comm _ _).trans_le hc.threshold) hc.small
    fun α γ f hf => hc.multiplier.bound α γ f hf).2.1 φ hφ

end Curvature.ProductSlab
