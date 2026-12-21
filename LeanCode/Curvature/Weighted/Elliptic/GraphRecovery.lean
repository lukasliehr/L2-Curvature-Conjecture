import Curvature.Weighted.Elliptic.GraphRecovery.Charts

/-!
# The fourth-power Hessian estimate in the fixed atlas

Lemma `st:fm016-3:graph-recovery`. The two bounds hold for the
same real scalar realization of the operator. Allowing arbitrary
finite upper bounds on the metric derivative and potential sizes
gives a single choice of constant across a family of metrics.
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
variable [MeasurableSpace M] [BorelSpace M] (A : AtlasData hg) {u V : M → ℝ}
    {δ : ℝ} {B W : ℝ≥0∞}

/-- Extended inequalities include both finite-input implications. -/
theorem graph_recovery_le (hV : A.Mixed V) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    (hB : A.Bg ≤ B) (hV₄ : eLpNorm V 4 A.μ ≤ W) (hb : B < ⊤)
    (hu : A.MemScalar 2 δ u) :
    A.fourth u ≤ A.graphCost A.Λ B W hd *
      (eLpNorm (operator hg V u) 4 A.μ + A.scalarNorm 2 δ u) ∧
    eLpNorm (operator hg V u) 4 A.μ ≤ A.graphCost A.Λ B W hd *
      (A.fourth u + A.scalarNorm 2 δ u) := by
  constructor
  · rcases lt_or_eq_of_le (le_top (a := eLpNorm (operator hg V u) 4 A.μ)) with hf|hf
    · have h := Finset.sum_le_sum (s := Finset.univ) fun q _ =>
        A.recovery_chart q hd hV hB hV₄ hb hu hf
      rw [← Finset.sum_mul] at h
      rw [CoreAtlas.graphCost,Finset.sum_add_distrib]
      exact h.trans (mul_le_mul_left (le_self_add.trans le_add_self) _)
    · rw [hf,top_add,ENNReal.mul_top (zero_lt_one.trans_le
        (A.graphCost_one A.Λ B W hd)).ne']
      exact le_top
  · let f := operator hg V u
    have hm (q) (_ : q ∈ Finset.univ) : AEStronglyMeasurable (A.ζ q * f) A.μ :=
      (A.smooth q).continuous.aestronglyMeasurable.mul
        (operator_measurable hg (A.source_local hV.weighted).1 hu.1)
    have he : (∑ q, A.ζ q * f) = f := by
      funext p
      rw [Finset.sum_apply]
      simp only [Pi.mul_apply,← Finset.sum_mul,A.partition,one_mul]
    have h := (eLpNorm_sum_le hm (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans
      (Finset.sum_le_sum fun q _ => A.forward_chart q hd hV hB hV₄ hb hu)
    rw [he,← Finset.sum_mul] at h
    rw [CoreAtlas.graphCost,Finset.sum_add_distrib]
    exact h.trans (mul_le_mul_left (le_add_self.trans le_add_self) _)

theorem graph_recovery (hV : A.Mixed V) (hd : δ ∈ Ico (-1/2:ℝ) 0) :
    let C := A.graphCost A.Λ A.Bg (eLpNorm V 4 A.μ) hd
    1 ≤ C ∧ C < ⊤ ∧ ∀ {u}, A.MemScalar 2 δ u →
      A.fourth u ≤ C * (eLpNorm (operator hg V u) 4 A.μ + A.scalarNorm 2 δ u) ∧
      eLpNorm (operator hg V u) 4 A.μ ≤ C * (A.fourth u + A.scalarNorm 2 δ u) :=
  ⟨A.graphCost_one _ _ _ hd,A.graphCost_finite _ _ hd hV.fourth.2,
    fun {_} hu => A.graph_recovery_le hV hd le_rfl le_rfl hV.Bg_finite hu⟩

end AtlasData
end Curvature.Weighted.Elliptic
