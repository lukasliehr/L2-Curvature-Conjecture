import Curvature.Aggregation.TensorCoarea.Moment

/-!
# The angular square of a synthesis

Lemma `st:fm136-5:tensor-coarea`, the measure theory on the base. The square `R` is an angular
integral of the squared length of the amplitude times the squared radial transform at the level of
the phase. Tonelli's theorem puts the base integral at a fixed angle inside. There the hypothesis
is a bound for every function of the level, which the coarea formula provides. The remaining
integral over the levels and the angles is given by the radial Plancherel identity.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Aggregation.TensorCoarea

open Angular (Space Sphere σ)
open Spectral (F synthesis synthesis_borel)

variable {X : Type*}

/-- The angular square `R(x) = ∫_E ρ(x,ω)²|F_g(φ(x,ω),ω)|² dω`. -/
def angularSquare (E : Set Sphere) (g : Space → ℂ) (φ : X → Sphere → ℝ) (ρ : X → Sphere → ℝ≥0∞)
    (x : X) : ℝ≥0∞ := ∫⁻ ω in E, ρ x ω^2 * ‖F g (φ x ω) ω‖ₑ^2 ∂σ

variable {E : Set Sphere} {g g' : Space → ℂ} {φ : X → Sphere → ℝ} {ρ : X → Sphere → ℝ≥0∞}

/-- The square does not depend on the representative of the datum, at every point. -/
theorem angularSquare_congr (d : Moment E g) (hg : Measurable g') (he : g =ᵐ[volume] g') (x : X) :
    angularSquare E g φ ρ x = angularSquare E g' φ ρ x := by
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [d.F_congr hg he] with ω hω
  rw [hω]

/-- Only the length on `E` enters the square. -/
theorem angularSquare_mono (hE : MeasurableSet E) {ρ' : X → Sphere → ℝ≥0∞} {x : X}
    (h : ∀ ω ∈ E, ρ x ω ≤ ρ' x ω) : angularSquare E g φ ρ x ≤ angularSquare E g φ ρ' x :=
  setLIntegral_mono' hE fun ω hω => mul_le_mul_left (pow_le_pow_left' (h ω hω) 2) _

section Measurable

variable [MeasurableSpace X]

theorem F_phase (d : Moment E g) (hφ : Measurable (Function.uncurry φ)) :
    Measurable fun z : X × Sphere => F g (φ z.1 z.2) z.2 :=
  Measurable.comp (g := fun z : ℝ × Sphere => F g z.1 z.2) (f := fun z : X × Sphere =>
    (Function.uncurry φ z,z.2)) d.F_borel (hφ.prodMk measurable_snd)

theorem angularSquare_borel (d : Moment E g) (hφ : Measurable (Function.uncurry φ))
    (hρ : Measurable (Function.uncurry ρ)) : Measurable (angularSquare E g φ ρ) :=
  Measurable.lintegral_prod_right' (ν := σ.restrict E)
    (f := fun z : X × Sphere => Function.uncurry ρ z^2 * ‖F g (φ z.1 z.2) z.2‖ₑ^2)
    ((hρ.pow_const 2).mul ((F_phase d hφ).enorm.pow_const 2))

/-- The bound of the integral of the angular square. The constant `C` bounds the base integral at
every fixed angle in `E` against every Borel function of the level. -/
theorem angularSquare_le {μ : Measure X} [SFinite μ] (hE : MeasurableSet E) (d : Moment E g)
    (hφ : Measurable (Function.uncurry φ)) (hρ : Measurable (Function.uncurry ρ)) {C : ℝ≥0∞}
    (H : ∀ ω ∈ E, ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ →
      ∫⁻ x, ρ x ω^2 * ψ (φ x ω) ∂μ ≤ C * ∫⁻ v, ψ v) :
    ∫⁻ x, angularSquare E g φ ρ x ∂μ ≤ ENNReal.ofReal (2*π) * C * moment g^2 := by
  have h1 : Measurable fun z : X × Sphere =>
      Function.uncurry ρ z^2 * ‖F g (φ z.1 z.2) z.2‖ₑ^2 :=
    (hρ.pow_const 2).mul ((F_phase d hφ).enorm.pow_const 2)
  have h2 (ω : Sphere) : Measurable fun v => ‖F g v ω‖ₑ^2 :=
    ((d.data.continuous ω).measurable.enorm).pow_const 2
  calc ∫⁻ x, angularSquare E g φ ρ x ∂μ
      = ∫⁻ ω in E, ∫⁻ x, ρ x ω^2 * ‖F g (φ x ω) ω‖ₑ^2 ∂μ ∂σ :=
        lintegral_lintegral_swap h1.aemeasurable
    _ ≤ ∫⁻ ω in E, C * (∫⁻ v, ‖F g v ω‖ₑ^2) ∂σ :=
        setLIntegral_mono' hE fun ω hω => H ω hω (fun v => ‖F g v ω‖ₑ^2) (h2 ω)
    _ = C * ∫⁻ ω in E, (∫⁻ v, ‖F g v ω‖ₑ^2) ∂σ := by
        refine lintegral_const_mul _ ?_
        exact Measurable.lintegral_prod_left' (μ := (volume : Measure ℝ))
          (f := fun z : ℝ × Sphere => ‖F g z.1 z.2‖ₑ^2) (d.F_borel.enorm.pow_const 2)
    _ ≤ C * (ENNReal.ofReal (2*π) * moment g^2) := mul_le_mul_right d.F_total _
    _ = _ := by ring

end Measurable

end Curvature.Aggregation.TensorCoarea
