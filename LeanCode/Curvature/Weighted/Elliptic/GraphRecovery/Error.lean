import Curvature.Weighted.Elliptic.GraphRecovery.Norms

/-!
# The fourth power of the lower-order terms

The constant for the remainder is uniform in the metric and
potential under the stated upper bounds. The representative used
to estimate the undifferentiated function is continuous, but the
operator and its derivatives are always measured on their a.e. classes.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix)
open Harmonic.MetricChange (jac changed)
open Extension.Ball.Density (D₁)
open RicciCoordinates (Mat)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Extension.Ball.Density (D₂)
open Green (covectorLength)
open Sobolev (axis)
open Mixed (unitIndex)

open GraphRecovery (density restriction error_norm)

namespace CoreAtlas
variable (A : CoreAtlas M) (q : A.Index) (Λ : ℝ) (B W : ℝ≥0∞)
    {δ : ℝ} (hd : δ ∈ Ico (-1/2:ℝ) 0)

def errorCost :=
  A.lowBudget Λ hd * (density Λ * W) +
    ENNReal.ofReal (A.slopeCost q Λ B) * (ENNReal.ofReal (√Λ) * (density Λ * A.lowBudget Λ hd)) +
    ENNReal.ofReal (√3 * Λ * 3) * A.lowBudget Λ hd * A.ηHess q

theorem errorCost_finite {W : ℝ≥0∞} (hW : W < ⊤) :
    A.errorCost q Λ B W hd < ⊤ := by
  have hh := A.lowBudget_finite Λ hd
  have hD : density Λ < ⊤ := ENNReal.ofReal_lt_top
  unfold errorCost
  have hk := A.ηHess_finite q
  finiteness

end CoreAtlas

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M] (A : AtlasData hg) {u V : M → ℝ}
    {δ : ℝ} (hd : δ ∈ Ico (-1/2:ℝ) 0) {B W : ℝ≥0∞} (q : A.Index)

theorem low_control (hu : A.MemScalar 2 δ u) :
    let H := A.lowBudget A.Λ hd * A.scalarNorm 2 δ u
    (∀ᵐ p ∂A.μ, ‖u p‖ ≤ H.toReal) ∧
    eLpNorm (covectorLength g (A.differential u)) 4 A.μ ≤ H ∧
    (∑ i, eLpNorm (gradient ⊤ (A.scalarPiece u i)) 4 volume) ≤ H := by
  intro H
  obtain ⟨v,⟨_,he,hv,_⟩,_⟩ := (A.low_uniform hd hu).2
  have h₄ : A.gradientTotal 4 u ≤ H := le_add_self.trans hv
  refine ⟨?_,le_self_add.trans h₄,le_add_self.trans h₄⟩
  have hf := ENNReal.mul_lt_top (A.lowBudget_finite A.Λ hd) hu.2
  filter_upwards [he] with p hp
  rw [← hp,← ENNReal.ofReal_le_iff_le_toReal hf.ne,ofReal_norm]
  have hw : 1 ≤ ENNReal.ofReal (A.w p ^ (-δ)) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_rpow (A.w_one p) (neg_nonneg.mpr hd.2.le))
  exact (le_mul_of_one_le_left zero_le hw).trans
    ((le_iSup (fun x => ENNReal.ofReal (A.w x ^ (-δ)) * ‖v x‖ₑ) p).trans
      ((le_self_add.trans le_self_add).trans hv))

theorem remainder_norm (hV : A.Mixed V) (hle : A.Bg ≤ B)
    (hW : eLpNorm V 4 A.μ ≤ W) (hb : B < ⊤) (hu : A.MemScalar 2 δ u) :
    eLpNorm (A.remainder q V u) 4 volume ≤ A.errorCost q A.Λ B W hd * A.scalarNorm 2 δ u := by
  let N := A.scalarNorm 2 δ u
  let H := A.lowBudget A.Λ hd * N
  let D := A.slopeCost q A.Λ B
  let K := √3 * A.Λ * 3
  let μ := (volume : Measure X).restrict (A.zone q)
  have hl := one_pos.trans_le A.one
  have hK : 0 ≤ K := by unfold K; positivity
  have hs : A.zone q ⊆ (A.chart q).target := A.image_target _
  have hm : MeasurableSet (A.zone q) := (A.closed_image q).measurableSet
  have hz : A.remainder q V u =ᵐ[volume.restrict (A.zone q)ᶜ] 0 := by
    filter_upwards [A.leading_off q hu.1,ae_restrict_mem hm.compl] with x hx hx'
    rw [remainder,Pi.add_apply,CoreAtlas.scalarPiece,A.piece_off q _ hx',hx,Pi.zero_apply,add_zero]
  rw [restriction hm hz]
  obtain ⟨h₀,h₁,_⟩ := A.low_control hd hu
  have hv : ∀ᵐ x ∂μ, ‖A.localValue q u x‖ ≤ H.toReal :=
    ae_restrict_of_ae_restrict_of_subset hs
      ((chart_ae hg (A.atlas q)).mp (ae_restrict_of_ae h₀))
  have ha : AEStronglyMeasurable (A.localValue q V) μ :=
    (chart_measurable hg (A.atlas q) hV.fourth.1).mono_measure (Measure.restrict_mono_set _ hs)
  have hd' : AEStronglyMeasurable (A.localGradient q u) μ :=
    ((hu.1 _ (A.atlas q)).of_le (by norm_num : 1 ≤ 2)).gradient_local.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono_set _ hs)
  have hh := (Extension.Ball.Density.D₂_continuous (A.η_smooth q)).aestronglyMeasurable (μ := μ)
  have he : ∀ᵐ x ∂μ, ‖A.remainder q V u x‖ ≤ ‖A.localValue q V x‖ * H.toReal +
      D * ‖A.localGradient q u x‖ + K * ‖D₂ (A.η q) x‖ * H.toReal := by
    filter_upwards [hv,A.remainder_point q V hu.1 hb hle] with x hx hx'
    exact hx'.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
      le_rfl) (mul_le_mul_of_nonneg_left hx (mul_nonneg hK (norm_nonneg _))))
  refine (error_norm ENNReal.toReal_nonneg (A.slopeCost_nonneg q B) hK ha hd' hh he).trans ?_
  have hF : H < ⊤ := ENNReal.mul_lt_top (A.lowBudget_finite _ hd) hu.2
  have hV' := (A.chart_four q V).trans (mul_le_mul_right hW _)
  have hD := (A.localGradient_four q hu.1).trans (mul_le_mul_right (mul_le_mul_right h₁ _) _)
  have hH : eLpNorm (D₂ (A.η q)) 4 μ ≤ A.ηHess q :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  rw [ENNReal.ofReal_mul hK,ENNReal.ofReal_toReal hF.ne]
  refine (add_le_add (add_le_add (mul_le_mul_right hV' _) (mul_le_mul_right hD _))
    (mul_le_mul_right hH _)).trans_eq ?_
  dsimp only [CoreAtlas.errorCost,K,H,N,D]
  ring

end AtlasData
end Curvature.Weighted.Elliptic
