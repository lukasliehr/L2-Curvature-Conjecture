import Curvature.Recovery.AtomData.Faces
import Curvature.Recovery.Budgets.Prefix

/-!
# The labels of the levels and the tests of the short datum

For Definition `st:fd179-1:prefix`. The level `u_σ(·,ω) = h` of field (1) is the level
`-σu_σ(·,ω) = c` of the wave product of field (2) with the label `c = -σh`. Both have the same
points, the same measure `n dt dA_t`, the same future generator and the same screen. The tests of
the short datum are written with the same `C_U`, `C_I'` and `α`, and the coefficient of the graph
weight in the residual bound is `α/θ`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Recovery.Budgets

open Aggregation.CapInputs (hilbertModel)
open Angular (Sphere)
open AtomData (place same_level)
open Harmonic (X)
open ProductSlab (chartConstant shortWaveConstant)
open ProductSlab.FixedPhase (atomConstant)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "A₂" => hilbertModel

namespace ReferenceProduct

variable {S : ℝ} (D : ReferenceProduct S)

private theorem levels_of_eq {j : D.jet.times × X → D.jet.times × X} (h : j = id)
    (σ : Strategy.Sign) (θ : Sphere) (a : ℝ)
    (H : j ⁻¹' {p | D.faces.u σ (p,θ) = a} = {q | D.wave.w D.wave.full σ θ q = -σ.val * a} ∧
      (((D.wave.null D.wave.full σ θ).nuL (-σ.val * a)).map Subtype.val).map j =
        (D.faces.signed (D.framed.slab.temporal D.framed.long) D.jet.euclidean.clock σ θ).face a ∧
      (∀ q, mfderiv A A₂ j q ((D.wave.null D.wave.full σ θ).L q) =
        D.faces.generator σ θ (j q)) ∧
      ∀ f : D.jet.times × X → ℝ, SmoothScalar A₂ f → ∀ q, mfderiv A A₂ j q
        ((D.wave.null D.wave.full σ θ).angular (f ∘ j) q) =
          D.faces.sectionGradient σ θ f (j q)) :
    {p | D.faces.u σ (p,θ) = a} = {q | D.wave.w D.wave.full σ θ q = -σ.val * a} ∧
      ((D.wave.null D.wave.full σ θ).nuL (-σ.val * a)).map Subtype.val =
        (D.faces.signed (D.framed.slab.temporal D.framed.long) D.jet.euclidean.clock σ θ).face a ∧
      (∀ q, mfderiv A A₂ id q ((D.wave.null D.wave.full σ θ).L q) = D.faces.generator σ θ q) ∧
      ∀ f : D.jet.times × X → ℝ, SmoothScalar A₂ f → ∀ q, mfderiv A A₂ id q
        ((D.wave.null D.wave.full σ θ).angular f q) = D.faces.sectionGradient σ θ f q := by
  subst h
  exact ⟨H.1,Measure.map_id.symm.trans H.2.1,H.2.2⟩

/-- **Definition** `st:fd179-1:prefix`, the last sentence. The level `u_σ(·,ω) = h` of the faces is
the level `-σu_σ(·,ω) = c` of the wave product with the label `c = -σh`. The two levels have the
same points and the same measure `n dt dA_t`. The identity between the two models of the product
maps the future generator to the future generator and the gradient along the screens to the gradient
along the screens. -/
theorem levels (σ : Strategy.Sign) (θ : Sphere) (a : ℝ) :
    {p | D.faces.u σ (p,θ) = a} = {q | D.wave.w D.wave.full σ θ q = -σ.val * a} ∧
      ((D.wave.null D.wave.full σ θ).nuL (-σ.val * a)).map Subtype.val =
        (D.faces.signed (D.framed.slab.temporal D.framed.long) D.jet.euclidean.clock σ θ).face a ∧
      (∀ q, mfderiv A A₂ id q ((D.wave.null D.wave.full σ θ).L q) = D.faces.generator σ θ q) ∧
      ∀ f : D.jet.times × X → ℝ, SmoothScalar A₂ f → ∀ q, mfderiv A A₂ id q
        ((D.wave.null D.wave.full σ θ).angular f q) = D.faces.sectionGradient σ θ f q :=
  D.levels_of_eq D.place_eq σ θ a (same_level D.same D.same_phases σ θ a)

end ReferenceProduct

namespace ShortDatum

variable {S : ℝ} {D : ProductSlab.Data S} {Cwave : ℝ} (P : ShortDatum D Cwave)

/-- The tests of field (2) of `st:fd179-1:prefix` with the same `C_U`, `C_I'`, `α` and the bound
`N_n` of `‖dn‖_{L^∞L³}`. The graph weight is `0 < θ ≤ 1` and the coefficient of the weight in the
residual bound is `α/θ`. -/
theorem tests : 0 < P.θ ∧ P.θ ≤ 1 ∧ 1 ≤ P.data.impulse.C_U ∧
    P.data.impulse.C_R = P.data.alpha / P.θ ∧
    P.data.impulse.C_U ^ 2 * P.data.impulse.C_I * P.data.alpha ≤ 1 / 2 ∧
    2 * √2 * P.data.impulse.C_U * P.data.impulse.C_I * (1 + P.C_S * P.N) * P.data.alpha * √S ≤
      1 / 2 ∧
    (chartConstant P.K * (1 + 3 * (3 + 2 * P.K)) +
        4 * √2 * P.data.impulse.C_U * P.data.impulse.C_I * (1 + atomConstant P.Kb)) *
      max 1 (√2 * (1 + P.C_S * P.N)) ≤ Cwave := by
  refine ⟨P.chart.pos,P.chart.chart.weight_le,P.data.impulse.one_le_C_U,
    (mul_div_cancel_right₀ _ P.chart.pos.ne').symm,P.first,P.data.small,le_of_eq_of_le ?_ P.wave_le⟩
  rw [shortWaveConstant,ProductSlab.entryConstant,ProductSlab.Impulse.ShortData.C_i,
    ProductSlab.Impulse.ShortData.M_n]
  ring

end ShortDatum
end Curvature.Recovery.Budgets
