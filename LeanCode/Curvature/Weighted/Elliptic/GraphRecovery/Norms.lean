import Curvature.Weighted.Elliptic.GraphRecovery.Pointwise
import Curvature.Weighted.Elliptic.Low.Uniform
import Curvature.Weighted.Elliptic.CentralEmbedding.Bounds

/-!
# Chart norms for the fourth-power estimate

All bounds use the original geometric volume and Euclidean volume
in the chart. The localized source and its leading term are supported
in the same closed set, even for merely measurable representatives.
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

namespace GraphRecovery

def density (Λ : ℝ) := ENNReal.ofReal (Λ ^ (3 / (2 * (4:ℝ≥0∞).toReal)))

theorem restriction {E : Type*} [NormedAddCommGroup E] {S : Set X} (hs : MeasurableSet S)
    {f : X → E} (h : f =ᵐ[volume.restrict Sᶜ] 0) :
    eLpNorm f 4 volume = eLpNorm f 4 (volume.restrict S) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs]
  apply eLpNorm_congr_ae
  filter_upwards [(ae_restrict_iff' hs.compl).mp h] with x hx
  by_cases hm : x ∈ S
  · exact (indicator_of_mem hm _).symm
  · exact (hx hm).trans (indicator_of_notMem hm _).symm

theorem error_norm {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure X} {r a : X → ℝ} {d : X → E} {h : X → F}
    {H D K : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (ha : AEStronglyMeasurable a μ) (hd : AEStronglyMeasurable d μ)
    (hh : AEStronglyMeasurable h μ)
    (he : ∀ᵐ x ∂μ, ‖r x‖ ≤ ‖a x‖ * H + D * ‖d x‖ + K * ‖h x‖ * H) :
    eLpNorm r 4 μ ≤ ENNReal.ofReal H * eLpNorm a 4 μ +
      ENNReal.ofReal D * eLpNorm d 4 μ + ENNReal.ofReal (K*H) * eLpNorm h 4 μ := by
  let v : X → ℝ := fun x => ‖a x‖
  let w : X → ℝ := fun x => ‖d x‖
  let z : X → ℝ := fun x => ‖h x‖
  have hm : eLpNorm r 4 μ ≤ eLpNorm (H • v + D • w + (K*H) • z) 4 μ := by
    refine eLpNorm_mono_ae (he.mono fun x hx => hx.trans ?_)
    rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply]
    dsimp only [v,w,z,smul_eq_mul]
    exact le_trans (le_of_eq (by ring)) (le_abs_self _)
  have h₁ : AEStronglyMeasurable (H • v) μ := ha.norm.const_smul _
  have h₂ : AEStronglyMeasurable (D • w) μ := hd.norm.const_smul _
  have h₃ : AEStronglyMeasurable ((K*H) • z) μ := hh.norm.const_smul _
  have hb := hm.trans ((eLpNorm_add_le (h₁.add h₂) h₃ (by norm_num)).trans
    (add_le_add (eLpNorm_add_le h₁ h₂ (by norm_num)) le_rfl))
  simpa only [eLpNorm_const_smul,Real.enorm_of_nonneg hH,Real.enorm_of_nonneg hD,
    Real.enorm_of_nonneg (mul_nonneg hK hH),v,w,z,eLpNorm_norm] using hb

end GraphRecovery
open GraphRecovery (density restriction)

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M] (A : AtlasData hg) (q : A.Index) {u : M → ℝ}

theorem chart_four (f : M → ℝ) :
    eLpNorm (A.localValue q f) 4 (volume.restrict (A.zone q)) ≤
      density A.Λ * eLpNorm f 4 A.μ := by
  have h := ((A.comparison q).scalar hg (A.atlas q)
    (A.chart q).open_source.measurableSet.nullMeasurableSet f 4).2
  rw [(A.chart q).image_source_eq_target] at h
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (A.image_target q))).trans
    (h.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _))

theorem piece_four (f : M → ℝ) :
    eLpNorm (A.scalarPiece f q) 4 volume ≤ density A.Λ * eLpNorm f 4 A.μ := by
  have hs : MeasurableSet (A.zone q) := (A.closed_image q).measurableSet
  have hz : A.scalarPiece f q =ᵐ[volume.restrict (A.zone q)ᶜ] 0 :=
    (ae_restrict_mem hs.compl).mono fun _ hx => A.piece_off _ _ hx
  rw [restriction hs hz]
  refine le_trans (eLpNorm_mono_ae ?_) (A.chart_four q f)
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [A.scalarPiece_on q f (A.image_target q hx),norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((Real.norm_of_nonneg (A.range _ _).1).trans_le
    (A.range _ _).2)

theorem localGradient_four (hu : LocalScalar 2 u) :
    eLpNorm (A.localGradient q u) 4 (volume.restrict (A.zone q)) ≤
      ENNReal.ofReal (√A.Λ) * (density A.Λ *
        eLpNorm (covectorLength g (A.differential u)) 4 A.μ) := by
  have hs : A.zone q ⊆ (A.chart q).target := A.image_target q
  have hc : MeasurableSet (A.zone q) := (A.closed_image q).measurableSet
  refine le_trans ?_ (mul_le_mul_right (A.chart_four q _) _)
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 4
  filter_upwards [ae_restrict_mem hc,ae_restrict_of_ae_restrict_of_subset hs
    (A.differential_chart hu (A.atlas q))] with x hx he
  have hi := ((A.comparison q).covector hg (A.atlas q)
    ((A.chart q).image_source_eq_target.symm.subset (hs hx)) (A.differential u)).1
  have hh := Real.sqrt_le_sqrt ((inv_mul_le_iff₀ (one_pos.trans_le A.one)).mp hi)
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (zero_le_one.trans A.one),
    Real.sqrt_sq (show 0 ≤ covectorLength g (A.differential u) ((A.chart q).symm x) from
      Real.sqrt_nonneg _),← he] at hh
  change _ ≤ √A.Λ * ‖covectorLength g (A.differential u) ((A.chart q).symm x)‖
  rw [Real.norm_of_nonneg (show 0 ≤ covectorLength g (A.differential u) ((A.chart q).symm x)
    from Real.sqrt_nonneg _)]
  exact hh

theorem scalarPiece_measurable (hu : AEStronglyMeasurable u A.μ) :
    AEStronglyMeasurable (A.scalarPiece u q) volume :=
  (aestronglyMeasurable_indicator_iff (A.chart q).open_target.measurableSet).mpr
    (((A.cutoff_smooth q).continuousOn.aestronglyMeasurable (A.chart q).open_target.measurableSet).smul
      (chart_measurable hg (A.atlas q) hu))

omit [MeasurableSpace M] [BorelSpace M] in
theorem leading_norm (hu : LocalScalar 2 u) :
    eLpNorm (A.leading q u) 4 volume ≤ ENNReal.ofReal (√3 * A.Λ) *
      eLpNorm (hessian ⊤ (A.scalarPiece u q)) 4 volume := by
  have hs : MeasurableSet (A.zone q) := (A.closed_image q).measurableSet
  rw [restriction hs (A.leading_off q hu)]
  refine le_trans ?_ (mul_le_mul_right (eLpNorm_mono_measure _
    (Measure.restrict_le_self (s := A.zone q))) _)
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 4
  filter_upwards [ae_restrict_mem hs] with x hx
  exact (scalar_contraction (A.inverseField q x) (hessian ⊤ (A.scalarPiece u q) x)).trans
    (mul_le_mul_of_nonneg_right (A.inverse_norm q (A.image_target q hx)) (norm_nonneg _))

end AtlasData
end Curvature.Weighted.Elliptic
