import Curvature.ProductSlab.Completed.Leaves

/-!
# The common chart

Definition `st:fm160-1:chart`. A common chart consists of a normal product with its phases, a cut
with `λ = Λ`, the energy balance of every face for all tests on its own closed strip, the section
and Sobolev bounds at `K`, the coefficient condition at `b = KMε`, the multiplier condition on the
full product at `β = M²ε`, the threshold `max(b,β) ≤ η ≤ η₀(K)` and a finite `L³` norm of the first
derivatives of the metric. The balance on the window and the bounds of complex scalars follow.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (Test)
open Optical.NormalizedPhase.Interval
open Restart.Completed (LeafMetrics SliceMetric metricSlope)
open _root_.Curvature.Sobolev.Homogeneous (DotH1)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ}

/-- The coordinate graph weight, equal to `η` for `0 < η ≤ 1` and to 1 otherwise. For the weights
of a common chart this means `η` if `η > 0` and 1 if `η = 0`. -/
def chartWeight (η : ℝ) : Ioc (0:ℝ) 1 :=
  if h : 0 < η ∧ η ≤ 1 then ⟨η,h⟩ else ⟨1,one_pos,le_rfl⟩

/-- The constant `C_f = 100C₁` with `C₁ = 10⁴K²`. -/
def chartConstant (K : ℝ) : ℝ := 100 * C₁ K

/-- Definition `st:fm160-1:chart`, the data of a common chart on the window with the constants
`Λ, K, ε, M` and the real number `η`. -/
structure CommonChart (D : Data S) (W : Window S) (Λ K ε M η : ℝ) : Prop where
  cut : D.Cut W Λ K
  balance : D.StripBalance W
  sections : D.Sections W K
  sobolev : D.Sobolev W K
  eps_nonneg : 0 ≤ ε
  one_le_M : 1 ≤ M
  coefficients : D.Coefficients W (K * (M * ε))
  multiplier : D.Multiplier D.full (M ^ 2 * ε)
  threshold : max (K * (M * ε)) (M ^ 2 * ε) ≤ η
  small : η ≤ η₀ K
  slope : metricSlope D.leaf W.a W.b < ⊤

theorem η₀_le_one {K : ℝ} (hK : 1 ≤ K) : η₀ K ≤ 1 := by
  refine inv_le_one_of_one_le₀ ?_
  have h₁ : 1 ≤ C₁ K := by
    rw [C₁]
    nlinarith
  nlinarith

theorem one_le_chartConstant {K : ℝ} (hK : 1 ≤ K) : 1 ≤ chartConstant K := by
  rw [chartConstant,C₁]
  nlinarith

namespace CommonChart

variable {D : Data S} {W : Window S} {Λ K ε M η : ℝ} (hc : CommonChart D W Λ K ε M η)
include hc

theorem weight_nonneg : 0 ≤ η := hc.coefficients.nonneg.trans ((le_max_left _ _).trans hc.threshold)

theorem weight_le : η ≤ 1 := hc.small.trans (η₀_le_one hc.cut.one_le)

/-- The graph weight is `η` if `η > 0` and 1 if `η = 0`. -/
theorem weight_eq : (0 < η → (chartWeight η : ℝ) = η) ∧ (η = 0 → (chartWeight η : ℝ) = 1) :=
  ⟨fun h => by rw [chartWeight,dif_pos ⟨h,hc.weight_le⟩],
    fun h => by rw [chartWeight,dif_neg fun h' => h'.1.ne' h]⟩

theorem weight_ge : η ≤ chartWeight η := by
  rcases hc.weight_nonneg.eq_or_lt with h | h
  · rw [hc.weight_eq.2 h.symm]
    exact hc.weight_le
  · exact (hc.weight_eq.1 h).ge

/-- The balance on the strips of the labels implies condition (i) of the cut. -/
theorem window_balance : D.Balance W := hc.balance.balance

theorem leafMetrics : LeafMetrics D.leaf W.a W.b Λ := hc.cut.leafMetrics

theorem sliceMetric {t : ℝ} (ht : t ∈ Icc W.a W.b) :
    SliceMetric (D.leaf t) Λ (metricSlope D.leaf W.a W.b).toReal :=
  hc.leafMetrics.slice hc.slope ht

/-- The Sobolev bound of compact smooth complex scalars, with the same constant. -/
theorem complex_scalar (r : W.J) {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) : eLpNorm f 6 (D.μ (D.time W r)) ≤ ENNReal.ofReal K *
      eLpNorm (fun x => Restart.Completed.length (D.form W r x) (fderiv ℝ f x)) 2
        (D.μ (D.time W r)) :=
  hc.sobolev.vector D.toFramed W r hf hk

/-- The bound on the complex gradient completion, whose inclusion in `L⁶` is injective. Every
gradient Cauchy sequence of compact smooth complex functions has a unique limit there, which is
its `L⁶` limit. -/
theorem complex_completion (r : W.J) :
    (∀ u : DotH1 ℂ ℂ, valueSize (D.form W r) u ≤
      ENNReal.ofReal K * gradientSize (D.form W r) u) ∧
    Function.Injective (DotH1.value (𝕜 := ℂ) (E := ℂ)) ∧
    ∀ φ : ℕ → _root_.Curvature.Sobolev.Homogeneous.Test ℂ,
      Tendsto (fun p : ℕ × ℕ => gradientSize (D.form W r) (testElement ℂ (φ p.1) -
        testElement ℂ (φ p.2))) atTop (𝓝 0) →
      ∃ u : DotH1 ℂ ℂ,
        Tendsto (fun n => gradientSize (D.form W r) (testElement ℂ (φ n) - u)) atTop (𝓝 0) ∧
        Tendsto (fun n => valueSize (D.form W r) (testElement ℂ (φ n) - u)) atTop (𝓝 0) ∧
        ∀ v : DotH1 ℂ ℂ,
          Tendsto (fun n => gradientSize (D.form W r) (testElement ℂ (φ n) - v)) atTop (𝓝 0) →
            v = u :=
  ⟨Framed.Sobolev.completion D.toFramed W hc.cut hc.sobolev r,fun _ _ h => Subtype.ext h,
    completion_cauchy (hc.cut.elliptic D.toFramed W r)⟩

omit hc in
/-- The supremum of the norms of an empty family of faces is zero. -/
theorem empty_faces [IsEmpty (Face D W)] (F : Face D W → ℝ≥0∞) : ⨆ H, F H = 0 := by
  rw [iSup_of_empty]
  rfl

/-- Lemma `st:fd160-1:restrict-chart`. The chart data restrict to every closed subinterval of
positive length, with the same constants and a spatial coefficient norm which is not larger. -/
theorem restrict {V : Window S} (h : Icc V.a V.b ⊆ Icc W.a W.b) :
    CommonChart D V Λ K ε M η ∧
      metricSlope D.leaf V.a V.b ≤ metricSlope D.leaf W.a W.b := by
  have hs : metricSlope D.leaf V.a V.b ≤ metricSlope D.leaf W.a W.b :=
    essSup_mono_measure (Measure.restrict_mono h le_rfl).absolutelyContinuous
  exact ⟨{
    cut := hc.cut.restrict h
    balance := hc.balance.restrict h
    sections := hc.sections.restrict h
    sobolev := hc.sobolev.restrict h
    eps_nonneg := hc.eps_nonneg
    one_le_M := hc.one_le_M
    coefficients := hc.coefficients.restrict h
    multiplier := hc.multiplier
    threshold := hc.threshold
    small := hc.small
    slope := hs.trans_lt hc.slope },hs⟩

omit hc in
/-- Lemma `st:fd160-1:restrict-chart` for a single time: bulk and face integrals over a singleton
vanish. -/
theorem singleton_integrals (t : ℝ) (F : W.J × Space → ℝ≥0∞) :
    (∫⁻ q in {q | q.1.val = t}, F q ∂D.vol W) = 0 ∧
      ∀ H : Face D W, (∫⁻ q in {q | q.1.val = t}, F q ∂H.measure) = 0 :=
  ⟨setLIntegral_measure_zero _ _ (D.vol_slice W t),
    fun H => setLIntegral_measure_zero _ _ (H.measure_time t)⟩

end CommonChart
end Curvature.ProductSlab
