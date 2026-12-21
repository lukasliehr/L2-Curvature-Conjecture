import Curvature.Weighted.Elliptic.Low

/-!
# Sixth powers and geometric gradient estimates

The norm and the constants in `st:weighted-elliptic-b:central-embedding`
are kept extended. The factors defined before the metric use only
the Riemannian comparison parameter, the atlas and fixed Euclidean
Sobolev constants.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open scoped Real

theorem central_six {u : X → ℝ} (hu : MemWeighted ⊤ 2 (-1/2) u) :
    eLpNorm u 6 volume ≤ ENNReal.ofReal Sobolev.S₃ * weightedNorm ⊤ 2 (-1/2) u := by
  have h := hu.of_le (by norm_num : 1 ≤ 2)
  have he := h.six.2.trans h.firstA_bound
  have hw : firstWeight (-1/2) = 0 := by norm_num [firstWeight]
  rw [hw,powWeight_zero,sixConstant,hw,abs_zero,ENNReal.ofReal_zero,add_zero,mul_one] at he
  exact he.trans (mul_le_mul_right (weightedNorm_mono_order (by decide : 1 ≤ 2) u ⊤ (-1/2)) _)

def derivativeFactor : ℝ≥0∞ :=
  1 + lowCost (-1/2) + ENNReal.ofReal (√2 * Sobolev.S₃)

theorem derivativeFactor_finite : derivativeFactor < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.one_lt_top,lowCost_finite _⟩,ENNReal.ofReal_lt_top⟩

theorem central_gradient {u : X → ℝ} (hu : MemWeighted ⊤ 2 (-1/2) u)
    {p : ℝ≥0∞} (hp : p ∈ ({2,4,6} : Set ℝ≥0∞)) :
    eLpNorm (gradient ⊤ u) p volume ≤ derivativeFactor * weightedNorm ⊤ 2 (-1/2) u := by
  have he (r : ℝ≥0∞) : eLpNorm (gradient ⊤ u) r volume = eLpNorm (ordered ⊤ 1 u) r volume :=
    eLpNorm_congr_norm_ae (.of_forall fun x => gradient_eq_ordered _ _ _)
  rw [derivativeFactor,add_mul,add_mul,one_mul]
  rcases hp with rfl|rfl|hp
  · rw [he]
    exact hu.metric_two.trans (le_self_add.trans le_self_add)
  · exact (gradient_bound (by norm_num) hu _ (by simp)).trans (le_add_self.trans le_self_add)
  · rw [Set.mem_singleton_iff.mp hp,he]
    exact hu.metric_six.1.trans le_add_self

namespace CoreAtlas
variable (A : CoreAtlas M)

def valueCost (Λ : ℝ) :=
  ∑ _q : A.Index, ENNReal.ofReal (Λ ^ (3 / (2 * (6:ℝ≥0∞).toReal))) *
    (ENNReal.ofReal Sobolev.S₃ * pieceCost)

def gradientCost (Λ : ℝ) (p : ℝ≥0∞) :=
  ENNReal.ofReal (Λ ^ (3 / (2 * p.toReal))) * ENNReal.ofReal (Real.sqrt Λ) *
    ∑ _q : A.Index, derivativeFactor * pieceCost

theorem valueCost_finite (Λ : ℝ) : A.valueCost Λ < ⊤ :=
  ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top pieceCost_finite)

theorem gradientCost_finite (Λ : ℝ) (p : ℝ≥0∞) : A.gradientCost Λ p < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.mul_lt_top derivativeFactor_finite pieceCost_finite)

end CoreAtlas

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M] (A : AtlasData hg) {u : M → ℝ}

theorem piece_scalar_norm (u : M → ℝ) (q : A.Index) (p : ℝ≥0∞) :
    eLpNorm (A.ζ q * u) p A.μ ≤ ENNReal.ofReal (A.Λ ^ (3 / (2 * p.toReal))) *
      eLpNorm (A.scalarPiece u q) p volume := by
  let c := A.chart q
  have he : c.source.indicator (A.ζ q * u) = A.ζ q * u := by
    funext x
    by_cases h : x ∈ c.source
    · exact indicator_of_mem h _
    have hz : A.ζ q x = 0 := by
      by_contra hn
      exact h (A.support_source q (subset_tsupport _ hn))
    rw [indicator_of_notMem h,Pi.mul_apply,hz,zero_mul]
  have hi : eLpNorm (A.ζ q * u) p A.μ = eLpNorm (A.ζ q * u) p (A.μ.restrict c.source) :=
    (congrArg (fun h => eLpNorm h p A.μ) he.symm).trans
      (eLpNorm_indicator_eq_eLpNorm_restrict c.open_source.measurableSet)
  have hb := ((A.comparison q).scalar hg (A.atlas q)
    c.open_source.measurableSet.nullMeasurableSet (A.ζ q * u) p).1
  refine hi.trans_le (hb.trans (mul_le_mul_right ?_ _))
  rw [(A.chart q).image_source_eq_target]
  exact (eLpNorm_congr_ae (p := p) ((ae_restrict_mem c.open_target.measurableSet).mono
    fun _ hx => (A.scalarPiece_on q u hx).symm)).trans_le
      (eLpNorm_mono_measure _ Measure.restrict_le_self)

theorem value_six (hu : A.MemScalar 2 (-1/2) u) :
    eLpNorm u 6 A.μ ≤ A.valueCost A.Λ * A.scalarNorm 2 (-1/2) u := by
  have hm (q) (_ : q ∈ Finset.univ) : AEStronglyMeasurable (A.ζ q * u) A.μ :=
    (A.smooth q).continuous.aestronglyMeasurable.mul (hu.1.measurable hg)
  have he : (∑ q, A.ζ q * u) = u := by
    funext p
    rw [Finset.sum_apply]
    simp only [Pi.mul_apply,← Finset.sum_mul,A.partition,one_mul]
  rw [CoreAtlas.valueCost,Finset.sum_mul]
  have h := eLpNorm_sum_le hm (by norm_num : (1:ℝ≥0∞) ≤ 6)
  rw [he] at h
  refine h.trans (Finset.sum_le_sum fun q _ => (A.piece_scalar_norm u q 6).trans ?_)
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_right ((central_six (A.piece_weighted le_rfl hu q)).trans
    (mul_le_mul_right (A.piece_bound le_rfl hu.1 q) _)) _

theorem derivative_norm (hu : A.MemScalar 2 (-1/2) u)
    {p : ℝ≥0∞} (hp : p ∈ ({2,4,6} : Set ℝ≥0∞)) :
    eLpNorm (Green.covectorLength g (A.differential u)) p A.μ ≤
      A.gradientCost A.Λ p * A.scalarNorm 2 (-1/2) u := by
  have hp' : 1 ≤ p := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  rw [CoreAtlas.gradientCost,mul_assoc (_ * _) (∑ _q : A.Index, derivativeFactor * pieceCost),
    Finset.sum_mul]
  refine (A.sum_norm hu.1 p hp').trans (mul_le_mul_right (Finset.sum_le_sum fun q _ => ?_) _)
  rw [mul_assoc]
  exact (central_gradient (A.piece_weighted le_rfl hu q) hp).trans
    (mul_le_mul_right (A.piece_bound le_rfl hu.1 q) _)

end AtlasData
end Curvature.Weighted.Elliptic
