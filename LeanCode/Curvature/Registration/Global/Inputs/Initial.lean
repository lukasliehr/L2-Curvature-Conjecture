import Curvature.Introduction.Development.LeafEstimates
import Curvature.Geometry.IsometricPullbacks.Intrinsic
import Curvature.DivCurl.CurvatureByData

/-!
# Curvature bound on the original initial leaf

Lemma 137.28 (`st:main-apriori-input:bounds`). Pull both intrinsic
terms back by the initial isometry, retaining the Borel measure. The
zeroth observer length uses four ambient slots even at an end face.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)
local notation "S₃" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
universe u v w z

variable {E : Type v} {H : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I Y}
    {t : Y → ℝ} {ι : D.M → Y} {F : ℝ × D.M → Y}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

attribute [local instance] Temporal.Space.leaf_countable

theorem curvatureSize_integral (s : J) :
    d.curvatureSize s =
      (∫⁻ p, ENNReal.ofReal (d.curvatureLength s p ^ 2) ∂d.volume s) ^ (1/2:ℝ) := by
  rw [curvatureSize,eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  norm_num
  apply congrArg (fun x : ℝ≥0∞ => x ^ (1/2:ℝ))
  apply lintegral_congr
  intro p
  rw [← ofReal_norm,Real.norm_eq_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

theorem curvature_by_datum (s : J) :
    d.curvatureSize s ≤ 19 * (d.datum s).P 0 := by
  let L := d.maximal_vacuum s
  have he : d.curvatureSize s = L.WSize b₀ 0 2 := (d.WSize_eq s 0).symm
  rw [he,L.WSize_zero,d.datum_P,L.intrinsic_zero]
  exact L.curvature_l2_by_data b₀

theorem initial_curvature_bound : d.curvatureSize ⟨0,J.zero⟩ ≤ 19 * D.P 0 := by
  let s : J := ⟨0,J.zero⟩
  have he : D.P 0 = (d.datum s).P 0 :=
    IsometricPullback.initial_size D (d.datum s) d.initialMap
      d.initial_pullback.1 d.initial_pullback.2 0
  rw [he]
  exact d.curvature_by_datum s

end Curvature.Development
