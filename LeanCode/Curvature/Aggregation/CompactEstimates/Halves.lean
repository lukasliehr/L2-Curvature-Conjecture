import Curvature.Aggregation.CompactEstimates.CurrentRows
import Curvature.Aggregation.CompactSpatial.Expansion

/-!
# The two ordered halves of the spatial current

For Lemma `st:fd140-2:compact-estimates`. With `Y = Lf+d f`, `W = N+N'` and `h = 1-s²` the amplitude
`Div₄((Yf'+fY')W/h)` is `H(θ,θ')+H(θ',θ)`, where
`H = (W(Y)f'+W(f)Y'+fY'W(log n))/h+YTf'+fTY'` and all derivatives of the coefficients are at the
first angle. The five terms are rows of the separated pairing, the first three with the inverse
degree two and the last two with the inverse degree at most three.
-/

open Filter Set MeasureTheory
open scoped ContDiff ENNReal NNReal
noncomputable section

namespace Curvature.Aggregation.CompactEstimates

open Angular (Space Sphere)
open CapInputs
open CompactNormal (CylinderScalar PairMeasure single)
open CompactSpatial (currentRate opposite_angles transportDivergence transportDivergence_eq)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (domain sinSq sumN)
open Optical.NormalData (Event)
open PreparedPair (nullSlope slopeSum)
open TransportCap (SliceFrame)

section Half

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D)
    (f Y : Event → Sphere → ℝ)

/-- `H = (W(Y)f'+W(f)Y'+fY'W(log n))/h+YTf'+fTY'` for two scalars `f`, `Y`. -/
def currentHalf (q : Event) (θ θ' : Sphere) : ℝ :=
  diff J (fun p => Y p θ) q ((0:ℝ),sumN P q θ θ') / sinSq P q θ θ' * f q θ' +
    diff J (fun p => f p θ) q ((0:ℝ),sumN P q θ θ') / sinSq P q θ θ' * Y q θ' +
      f q θ * Y q θ' * diff J (fun p => Real.log (D.n p)) q ((0:ℝ),sumN P q θ θ') /
        sinSq P q θ θ' +
      Y q θ * currentRate P q θ θ' * f q θ' + f q θ * currentRate P q θ θ' * Y q θ'

/-- `Div₄(𝒮W/h) = H(θ,θ')+H(θ',θ)` where `h > 0`. -/
theorem transportDivergence_half (hf : P.JointFunction f) {q : Event} {θ θ' : Sphere}
    (h₀ : q ∈ domain P θ θ') : transportDivergence P f f q θ θ' =
      currentHalf P f (nullSlope P f) q θ θ' + currentHalf P f (nullSlope P f) q θ' θ := by
  obtain ⟨-,a₁,-,a₂⟩ := opposite_angles P h₀.1.1 θ θ'
  rw [transportDivergence_eq hf hf h₀,currentHalf,currentHalf,a₁,a₂,slopeSum]
  ring

end Half

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : GeometryConstants}

/-- The products of the caps of `Y` and `Y'` are at most `D_m D_n E L` in `L¹(μ)`. -/
def CapProduct (P : GeometryPair κ G) (μ : Measure Event) (e : SliceFrame G.slab) {a b : ℕ}
    (Y : Event → Sphere → Slots a) (Y' : Event → Sphere → Slots b) (L : ℝ) : Prop :=
  ∀ m n : ℕ, ∫⁻ q, ‖P.A 0 e 1 m Y q‖ₑ * ‖P.A 1 e 1 n Y' q‖ₑ ∂μ ≤
    ENNReal.ofReal (P.D m * P.D n * P.E * L)

/-- One ordered half is a row with the cost `Λ⁻²θ₀⁻²L+Λ⁻²θ₀⁻³L'`, where `L` bounds the products of
the caps in the first three terms and `L'` those with `Θ` and `α`. -/
theorem half_row (P : GeometryPair κ G) {μ : Measure Event} (hμ : PairMeasure P μ)
    (e : SliceFrame G.slab) {f Y : Event → Sphere → ℝ} (hf : CylinderScalar P f)
    (hY : CylinderScalar P Y) {L L' : ℝ} (hL : 0 ≤ L) (hL' : 0 ≤ L')
    (h₁ : CapProduct P μ e (realArray e (slopeTensor G Y)) (fun q θ => single (f q θ)) L)
    (h₂ : CapProduct P μ e (realArray e (slopeTensor G f)) (fun q θ => single (Y q θ)) L)
    (h₃ : ∀ m n : ℕ, ∫⁻ q, ‖P.A 0 e 1 m (fun q θ => single (f q θ)) q‖ₑ *
      ‖P.A 1 e 1 n (fun q θ => single (Y q θ)) q‖ₑ * ‖G.lapseArray e q‖ₑ ∂μ ≤
        ENNReal.ofReal (P.D m * P.D n * P.E * L))
    (h₄ : CapProduct P μ e (realArray e (shearTensor G Y)) (fun q θ => single (f q θ)) L')
    (h₅ : CapProduct P μ e (realArray e (turnTensor G Y)) (fun q θ => single (f q θ)) L')
    (h₆ : CapProduct P μ e (realArray e (shearTensor G f)) (fun q θ => single (Y q θ)) L')
    (h₇ : CapProduct P μ e (realArray e (turnTensor G f)) (fun q θ => single (Y q θ)) L') :
    RowPairing P μ (currentHalf G.phase f Y)
      ((2 * slopeConstant κ + lapseConstant κ) *
          (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-2:ℤ) * (P.E * L)) +
        2 * rateConstant κ * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-3:ℤ) * (P.E * L'))) := by
  have r₁ := slope_row P hμ e hf hL hY h₁
  have r₂ := slope_row P hμ e hY hL hf h₂
  have r₃ := lapse_row P hμ e hY hL hf h₃
  have r₄ := rate_row P hμ e hf hL' hY h₄ h₅
  have r₅ := rate_row P hμ e hY hL' hf h₆ h₇
  exact ((((r₁.add hμ r₂).add hμ r₃).add hμ r₄).add hμ r₅).mono (le_of_eq (by ring))

end Curvature.Aggregation.CompactEstimates
