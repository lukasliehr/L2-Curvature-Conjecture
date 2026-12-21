import Curvature.Weighted.Elliptic.Low.Classical

/-!
# Uniform constants for a common atlas

Choose all constants for `st:fm016-3:low-derivatives` and the
embedding in `st:a3-jacobi:weaker` before the metric is supplied.
Only the comparison parameter is used in changing chart norms.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
namespace CoreAtlas
variable (A : CoreAtlas M) (Λ : ℝ) {δ : ℝ} (hd : δ ∈ Ico (-1/2:ℝ) 0)

def chartFactor (p : ℝ≥0∞) := ENNReal.ofReal (Λ ^ (3 / (2 * p.toReal))) *
  ENNReal.ofReal (Real.sqrt Λ)

def gradientBudget (p : ℝ≥0∞) :=
  (chartFactor Λ p + 1) * (∑ _q : A.Index, (A.piece_estimates hd).choose)

def lowBudget := (A.height_sum hd.2.le).choose * (A.piece_estimates hd).choose +
  A.gradientBudget Λ hd 3 + A.gradientBudget Λ hd 4

def classicalBudget := A.lowBudget Λ hd +
  ∑ _q : A.Index, (A.classical_pieces hd).choose * ENNReal.ofReal Λ

theorem gradientBudget_finite (p : ℝ≥0∞) : A.gradientBudget Λ hd p < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,ENNReal.one_lt_top⟩)
    (ENNReal.sum_lt_top.mpr fun _ _ => (A.piece_estimates hd).choose_spec.1)

theorem lowBudget_finite : A.lowBudget Λ hd < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top
    (A.height_sum hd.2.le).choose_spec.1 (A.piece_estimates hd).choose_spec.1,
      A.gradientBudget_finite Λ hd 3⟩,A.gradientBudget_finite Λ hd 4⟩

theorem classicalBudget_finite : A.classicalBudget Λ hd < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨A.lowBudget_finite Λ hd,ENNReal.sum_lt_top.mpr
    fun _ _ => ENNReal.mul_lt_top (A.classical_pieces hd).choose_spec.1 ENNReal.ofReal_lt_top⟩

end CoreAtlas

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M] (A : AtlasData hg)
    {δ : ℝ} (hd : δ ∈ Ico (-1/2:ℝ) 0) {u : M → ℝ}

theorem gradient_uniform (hu : A.MemScalar 2 δ u) (p : ℝ≥0∞)
    (hp : p ∈ ({3,4} : Set ℝ≥0∞)) :
    A.gradientTotal p u ≤ A.gradientBudget A.Λ hd p * A.scalarNorm 2 δ u := by
  have hp' : 1 ≤ p := by
    rcases hp with rfl|hp
    · norm_num
    · rw [Set.mem_singleton_iff.mp hp]
      norm_num
  refine (add_le_add (A.sum_norm hu.1 p hp') le_rfl).trans ?_
  rw [CoreAtlas.gradientBudget,mul_assoc,Finset.sum_mul,add_mul,one_mul]
  have hi (q : A.Index) : eLpNorm (gradient ⊤ (A.scalarPiece u q)) p volume ≤
      (A.piece_estimates hd).choose * A.scalarNorm 2 δ u := by
    obtain ⟨_,_,_,_,hb⟩ := (A.piece_estimates hd).choose_spec.2 hu q
    exact hb p hp
  have hl := Finset.sum_le_sum (s := Finset.univ) fun q _ => hi q
  exact add_le_add (mul_le_mul_right hl _) hl

theorem low_uniform (hu : A.MemScalar 2 δ u) :
    Green.WeakDifferential hg univ u (A.differential u) ∧
    ∃! v : M → ℝ, Continuous v ∧ v =ᵐ[A.μ] u ∧
      A.lowNorm δ u v ≤ A.lowBudget A.Λ hd * A.scalarNorm 2 δ u ∧ A.Vanishes v := by
  choose z hz he hc _ using (A.piece_estimates hd).choose_spec.2 hu
  have h₀ : Continuous (A.assemble z) :=
    continuous_finsetSum _ fun q _ => A.pull_continuous q (hz q) (he q)
  have he' := A.assemble_ae hg he
  have hi := (A.height_sum hd.2.le).choose_spec.2 hz he hc
  rw [← mul_assoc] at hi
  have ht := hi.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (A.height_sum hd.2.le).choose_spec.1
      (A.piece_estimates hd).choose_spec.1) hu.2)
  refine ⟨A.weak_differential hd hu,A.assemble z,⟨h₀,he',?_,A.toCoreAtlas.decay hd.2 ht⟩,
    fun _ hv => CoreAtlas.continuous_unique hv.1 h₀ (hv.2.1.trans he'.symm)⟩
  rw [CoreAtlas.lowBudget,add_mul,add_mul]
  exact add_le_add (add_le_add hi (A.gradient_uniform hd hu 3 (by simp)))
    (A.gradient_uniform hd hu 4 (by simp))

end AtlasData
end Curvature.Weighted.Elliptic
