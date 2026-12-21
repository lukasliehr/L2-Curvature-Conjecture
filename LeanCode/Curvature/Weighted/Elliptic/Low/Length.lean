import Curvature.Weighted.Elliptic.Low.Derivative
import Curvature.Green.Comparison.Norm

/-!
# Geometric gradient norms

For `st:fm016-3:low-derivatives`, integrate the dual lengths of the
individual covectors only on their supporting chart sources.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Green (Covector covectorLength entries)
open Bundle
open scoped Matrix

variable [MeasurableSpace M] [BorelSpace M]

omit [ConnectedSpace M] [T2Space M] in
theorem covector_measurable (hg : IsRiemannian I g) (α : Covector M)
    (h : ∀ c ∈ maximalAtlas I ∞ M, ∀ i, AEStronglyMeasurable
      (fun x => entries c α x i) (volume.restrict c.target)) :
    AEStronglyMeasurable (covectorLength g α) (Harmonic.volumeMeasure hg) := by
  apply measurable_of_charts hg
  intro c hc
  let G := Harmonic.metricMatrix c g
  let F (x : X) := (entries c α x).ofLp ⬝ᵥ (G x)⁻¹ *ᵥ (entries c α x).ofLp
  have ha (i j) : AEStronglyMeasurable (fun x => (G x)⁻¹ i j) (volume.restrict c.target) :=
    ((RicciCoordinates.coord_regular (Harmonic.metricMatrix_two hg hc).inverse_regular i j).continuousOn).aestronglyMeasurable c.open_target.measurableSet
  have hf : AEStronglyMeasurable F (volume.restrict c.target) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
      (h c hc i).mul (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
        (ha i j).mul (h c hc j))
  refine (Real.continuous_sqrt.comp_aestronglyMeasurable hf).congr ?_
  filter_upwards [ae_restrict_mem c.open_target.measurableSet] with x hx
  exact congrArg Real.sqrt (Green.Comparison.covector_identity hg hc hx α).symm

namespace AtlasData
variable (A : AtlasData hg) {u : M → ℝ}

theorem derivative_measurable (hu : LocalScalar 2 u) :
    AEStronglyMeasurable (covectorLength g (A.differential u)) A.μ :=
  covector_measurable hg _ fun _ hc i =>
    (A.differential_weak hu hc i).target.aestronglyMeasurable

theorem contribution_measurable (hu : LocalScalar 2 u) (q : A.Index) :
    AEStronglyMeasurable (covectorLength g (A.contribution q u)) A.μ :=
  covector_measurable hg _ fun _ hc i =>
    (A.contribution_weak hu q hc i).target.aestronglyMeasurable

omit [MeasurableSpace M] [BorelSpace M] in
theorem length_sum (u : M → ℝ) (p : M) :
    covectorLength g (A.differential u) p ≤
      ∑ q, covectorLength g (A.contribution q u) p := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  have he (α : Covector M) : covectorLength g α p = ‖(g p).inverse (α p)‖ :=
    (Green.covectorLength_eq hg α p).trans (hg.tangent_norm _ _).symm
  simp only [he,CoreAtlas.differential,Finset.sum_apply,map_sum]
  exact norm_sum_le _ _

def chartCost (p : ℝ≥0∞) := ENNReal.ofReal (A.Λ ^ (3 / (2 * p.toReal))) *
  ENNReal.ofReal (Real.sqrt A.Λ)

omit [MeasurableSpace M] [BorelSpace M] in
theorem chartCost_finite (p : ℝ≥0∞) : A.chartCost p < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem contribution_norm (u : M → ℝ) (q : A.Index) (p : ℝ≥0∞) :
    eLpNorm (covectorLength g (A.contribution q u)) p A.μ ≤
      A.chartCost p * eLpNorm (gradient ⊤ (A.scalarPiece u q)) p volume := by
  let c := A.chart q
  let f := covectorLength g (A.contribution q u)
  have he : c.source.indicator f = f := by
    funext x
    by_cases h : x ∈ c.source
    · exact indicator_of_mem h _
    rw [indicator_of_notMem h]
    simp [f,covectorLength,A.contribution_off q u h]
  have hb := ((A.comparison q).scalar hg (A.atlas q)
    c.open_source.measurableSet.nullMeasurableSet f p).1
  have hi : eLpNorm f p A.μ = eLpNorm f p (A.μ.restrict c.source) :=
    (congrArg (fun h => eLpNorm h p A.μ) he.symm).trans
      (eLpNorm_indicator_eq_eLpNorm_restrict c.open_source.measurableSet)
  refine hi.trans_le (hb.trans ?_)
  rw [chartCost,mul_assoc]
  refine mul_le_mul_right ?_ _
  have hx : ∀ᵐ x ∂volume.restrict (c '' c.source),
      ‖(f ∘ c.symm) x‖ ≤ Real.sqrt A.Λ * ‖gradient ⊤ (A.scalarPiece u q) x‖ := by
    filter_upwards [ae_restrict_mem
      (show MeasurableSet (c '' c.source) by rw [c.image_source_eq_target]; exact c.open_target.measurableSet)]
      with x hx
    have hc := (A.comparison q).covector hg (A.atlas q) hx (A.contribution q u)
    have ht : x ∈ c.target := c.image_source_eq_target.subset hx
    have hl := Real.sqrt_le_sqrt hc.2
    rw [Real.sqrt_mul (zero_lt_one.trans_le A.one).le,Real.sqrt_sq (norm_nonneg _),
      A.contribution_entries q u ht,Real.sqrt_sq (show 0 ≤ f (c.symm x) from Real.sqrt_nonneg _)] at hl
    rwa [Function.comp_apply,Real.norm_of_nonneg (show 0 ≤ f (c.symm x) from Real.sqrt_nonneg _)]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hx p).trans
    (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

theorem sum_norm (hu : LocalScalar 2 u) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    eLpNorm (covectorLength g (A.differential u)) p A.μ ≤
      A.chartCost p * ∑ q, eLpNorm (gradient ⊤ (A.scalarPiece u q)) p volume := by
  rw [Finset.mul_sum]
  let f (q : A.Index) := covectorLength g (A.contribution q u)
  have hm (q) (_ : q ∈ Finset.univ) : AEStronglyMeasurable (f q) A.μ :=
    A.contribution_measurable hu q
  refine le_trans (b := eLpNorm (∑ q, f q) p A.μ) (eLpNorm_mono fun x => ?_)
    ((eLpNorm_sum_le hm hp).trans (Finset.sum_le_sum fun q _ => A.contribution_norm u q p))
  rw [Finset.sum_apply,Real.norm_of_nonneg (show 0 ≤ covectorLength _ _ _ from Real.sqrt_nonneg _)]
  exact (A.length_sum u x).trans (le_abs_self _)

end AtlasData
end Curvature.Weighted.Elliptic
