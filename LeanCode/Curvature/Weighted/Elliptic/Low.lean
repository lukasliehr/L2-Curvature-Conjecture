import Curvature.Weighted.Elliptic.Low.Continuous
import Curvature.Weighted.Elliptic.Low.Length

/-!
# Low derivatives on a fixed atlas

`st:fm016-3:low-derivatives`. The two gradient norms are measured
in the metric, while the piece norms use Lebesgue measure and the
ordered Euclidean coordinates. All constants are chosen before the
scalar field.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M] (A : AtlasData hg)
    {δ : ℝ} {u : M → ℝ}

def gradientTotal (p : ℝ≥0∞) (u : M → ℝ) :=
  eLpNorm (Green.covectorLength g (A.differential u)) p A.μ +
    ∑ q, eLpNorm (gradient ⊤ (A.scalarPiece u q)) p volume

def lowNorm (δ : ℝ) (u v : M → ℝ) :=
  A.height δ v + A.gradientTotal 3 u + A.gradientTotal 4 u

theorem gradient_estimate (hd : δ ∈ Ico (-1/2:ℝ) 0)
    (p : ℝ≥0∞) (hp : p ∈ ({3,4} : Set ℝ≥0∞)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {u}, A.MemScalar 2 δ u →
      A.gradientTotal p u ≤ C * A.scalarNorm 2 δ u := by
  obtain ⟨B,hB,h⟩ := A.piece_estimates hd
  refine ⟨(A.chartCost p + 1) * (∑ _q : A.Index, B),ENNReal.mul_lt_top
    (ENNReal.add_lt_top.mpr ⟨A.chartCost_finite p,by finiteness⟩)
    (ENNReal.sum_lt_top.mpr fun _ _ => hB),fun {u} hu => ?_⟩
  have hp' : 1 ≤ p := by
    rcases hp with rfl|hp
    · norm_num
    · rw [Set.mem_singleton_iff.mp hp]
      norm_num
  refine (add_le_add (A.sum_norm hu.1 p hp') le_rfl).trans ?_
  rw [mul_assoc,Finset.sum_mul,add_mul,one_mul]
  have hi (q : A.Index) : eLpNorm (gradient ⊤ (A.scalarPiece u q)) p volume ≤
      B * A.scalarNorm 2 δ u := by
    obtain ⟨_,_,_,_,hb⟩ := h hu q
    exact hb p hp
  have hl := Finset.sum_le_sum (s := Finset.univ) fun q _ => hi q
  exact add_le_add (mul_le_mul_right hl _) hl

theorem weak_differential (hd : δ ∈ Ico (-1/2:ℝ) 0) (hu : A.MemScalar 2 δ u) :
    Green.WeakDifferential hg univ u (A.differential u) := by
  letI : IsLocallyFiniteMeasure A.μ := (hg.toSmoothMetric.volumeMeasure_properties _).1
  obtain ⟨_,_,hc⟩ := A.continuous_bound hg hd
  obtain ⟨v,⟨hv,he,_⟩,_⟩ := hc hu
  obtain ⟨C,hC,h⟩ := A.gradient_estimate hd 3 (by simp)
  have ht := (h hu).trans_lt (ENNReal.mul_lt_top hC hu.2)
  have hm : MemLp (Green.covectorLength g (A.differential u)) 3 A.μ :=
    ⟨A.derivative_measurable hu.1,lt_of_le_of_lt le_self_add ht⟩
  refine ⟨isOpen_univ,?_,⟨(Green.LocalLp.of_memLp hm).mono_exponent (by norm_num),
    fun _ hc _ i => (A.differential_weak hu.1 hc i).target.aestronglyMeasurable⟩,
    fun _ hc _ i => A.differential_weak hu.1 hc i⟩
  intro K _ hK
  exact (memLp_one_iff_integrable.mpr
    (hv.continuousOn.integrableOn_compact (μ := A.μ) hK)).ae_eq (ae_restrict_of_ae he)

theorem low_derivatives (hd : δ ∈ Ico (-1/2:ℝ) 0) : ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ {u}, A.MemScalar 2 δ u →
      Green.WeakDifferential hg univ u (A.differential u) ∧
      ∃! v : M → ℝ, Continuous v ∧ v =ᵐ[A.μ] u ∧
        A.lowNorm δ u v ≤ C * A.scalarNorm 2 δ u ∧ A.Vanishes v := by
  obtain ⟨B,hB,hb⟩ := A.continuous_bound hg hd
  obtain ⟨C,hC,hc⟩ := A.gradient_estimate hd 3 (by simp)
  obtain ⟨D,hD,hd'⟩ := A.gradient_estimate hd 4 (by simp)
  refine ⟨B+C+D,ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hB,hC⟩,hD⟩,
    fun {u} hu => ⟨A.weak_differential hd hu,?_⟩⟩
  obtain ⟨v,⟨hv,he,hv',ht⟩,_⟩ := hb hu
  refine ⟨v,⟨hv,he,?_,ht⟩,fun w hw => CoreAtlas.continuous_unique hw.1 hv (hw.2.1.trans he.symm)⟩
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add hv' (hc hu)) (hd' hu)

end AtlasData
end Curvature.Weighted.Elliptic
