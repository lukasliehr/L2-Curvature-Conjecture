import Curvature.Weighted.Elliptic.Source.Ratio
import Curvature.Weighted.Elliptic.Geometry

/-!
# One weighted partition piece

The index-zero end exponent is −γ−3/2. On cores the Fourier norm
at order zero has weight one. Transfer each restricted coordinate
measure by the original inverse chart, keeping the support of the
partition factor visible during the comparison.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : AtlasData hg) (γ : ℝ) (q : A.Index)

def physical (f : M → ℝ) (p : M) := A.w p ^ (-γ-3/2) * f p

def summand (f : M → ℝ) (p : M) := A.ζ q p * A.physical γ f p

def weightedArray (v : X → E) (x : X) :=
  A.ζ q ((A.chart q).symm x) • (A.coordinateWeight q x ^ (-γ-3/2) • v x)

def chartSize (v : X → E) :=
  eLpNorm (A.weightedArray γ q v) 2 (volume.restrict (A.chart q).target)

theorem weighted_piece_sq (v : X → E) :
    A.pieceSq 0 γ q (A.piece q v) = A.chartSize γ q v ^ 2 := by
  rw [A.pieceSq_zero,chartSize,
    ← eLpNorm_indicator_eq_eLpNorm_restrict (A.chart q).open_target.measurableSet]
  apply congrArg (· ^ 2)
  apply congrArg (fun f : X → E => eLpNorm f 2 volume)
  funext x
  have he : Sum.elim (fun _ => factor γ 0 x) (fun _ => (1:ℝ)) q =
      A.coordinateWeight q x ^ (-γ-3/2) := by
    cases q with
    | inl i => simp [factor,exponent,CoreAtlas.coordinateWeight]
    | inr i => simp [CoreAtlas.coordinateWeight]
  rw [he,CoreAtlas.piece]
  by_cases hx : x ∈ (A.chart q).target
  · rw [indicator_of_mem hx,indicator_of_mem hx,weightedArray,smul_comm]
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,smul_zero]

theorem weighted_array_ratio {C B : ℝ≥0∞}
    (hw : ∀ p ∈ tsupport (A.ζ q), Ratio C
      (ENNReal.ofReal (A.w p ^ (-γ-3/2)))
      (ENNReal.ofReal (A.coordinateWeight q (A.chart q p) ^ (-γ-3/2))))
    {v : X → E} {f : M → ℝ}
    (hv : ∀ x ∈ (A.chart q).target, Ratio B ‖v x‖ₑ ‖f ((A.chart q).symm x)‖ₑ)
    {x : X} (hx : x ∈ (A.chart q).target) :
    Ratio (C*B) ‖A.weightedArray γ q v x‖ₑ
      ‖(A.summand γ q f ∘ (A.chart q).symm) x‖ₑ := by
  let p := (A.chart q).symm x
  by_cases hs : p ∈ tsupport (A.ζ q)
  · have hh := hw p hs
    rw [show A.chart q p = x from (A.chart q).right_inv hx] at hh
    have h₁ : 0 ≤ A.coordinateWeight q x := by
      cases q with
      | inl i => exact (weight_pos x).le
      | inr i => exact zero_le_one
    have h₂ : 0 ≤ A.w p := zero_le_one.trans (A.w_one _)
    change Ratio _ ‖A.ζ q p • (A.coordinateWeight q x ^ (-γ-3/2) • v x)‖ₑ
      ‖A.ζ q p * (A.w p ^ (-γ-3/2) * f p)‖ₑ
    rw [enorm_smul,enorm_smul,enorm_mul,enorm_mul,
      Real.enorm_of_nonneg (Real.rpow_nonneg h₁ _),
      Real.enorm_of_nonneg (Real.rpow_nonneg h₂ _)]
    exact (hh.symm.mul (hv x hx)).mul_left _
  · have hz : A.ζ q p = 0 := by
      by_contra hn
      exact hs (subset_tsupport _ hn)
    simp [weightedArray,Function.comp,summand,show A.ζ q ((A.chart q).symm x) = 0 from hz,Ratio]

variable [MeasurableSpace M] [BorelSpace M]

theorem summand_size (f : M → ℝ) :
    eLpNorm (A.summand γ q f) 2 (A.μ.restrict (A.chart q).source) =
      eLpNorm (A.summand γ q f) 2 A.μ := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (A.chart q).open_source.measurableSet]
  congr 1
  funext x
  by_cases hx : x ∈ (A.chart q).source
  · exact indicator_of_mem hx _
  · have hz : A.ζ q x = 0 := by
      by_contra hn
      exact hx (A.support_source q (subset_tsupport _ hn))
    rw [indicator_of_notMem hx]
    simp [summand,hz]

theorem piece_comparison (B : ℝ≥0∞) (hb : B < ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {v : X → E} {f : M → ℝ},
      (∀ x ∈ (A.chart q).target, Ratio B ‖v x‖ₑ ‖f ((A.chart q).symm x)‖ₑ) →
      Ratio C (A.chartSize γ q v) (eLpNorm (A.summand γ q f) 2 A.μ) := by
  obtain ⟨C,hc,hw⟩ := A.weight_ratio q (-γ-3/2)
  let c := ENNReal.ofReal (A.Λ ^ (3 / (2 * (2:ℝ≥0∞).toReal)))
  refine ⟨C * B * c, ENNReal.mul_lt_top (ENNReal.mul_lt_top hc hb) ENNReal.ofReal_lt_top,?_⟩
  intro v f hv
  have hs := (A.comparison q).scalar hg (A.atlas q)
    (A.chart q).open_source.measurableSet.nullMeasurableSet (A.summand γ q f) 2
  rw [(A.chart q).image_source_eq_target] at hs
  rw [← A.summand_size γ q f]
  refine Ratio.trans (D := c) (C := C * B) ?_ ⟨hs.2,hs.1⟩
  refine Ratio.lp (ENNReal.mul_lt_top hc hb) ?_
  filter_upwards [ae_restrict_mem (A.chart q).open_target.measurableSet] with x hx
  exact A.weighted_array_ratio γ q hw hv hx

end Curvature.Weighted.Elliptic.AtlasData
