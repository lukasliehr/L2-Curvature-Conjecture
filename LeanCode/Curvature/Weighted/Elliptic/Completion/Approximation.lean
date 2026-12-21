import Curvature.Weighted.Elliptic.Completion.Approximation.Estimate

/-!
# Compact approximants supported in each partition chart

Euclidean part of `st:weighted-elliptic-a:AE-complete`. Use a single
sequence of smooth compact tests for both limits. A cutoff smooth on
all of Euclidean space retains the prescribed support in the chart
image and only costs its fixed finite L³ gradient norm.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Weighted.Elliptic
open Sobolev (classicalGradient Gradient HasWeakGradient)

theorem ChartCutoff.approximate {F O : Set X} {b : X → ℝ} (hb : ChartCutoff F O b)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {z : X → E} {D : X → Gradient 3 E}
    (hz : MemLp z 6 volume) (hd : MemLp D 2 volume) (hw : HasWeakGradient ⊤ z D)
    (hs : ∀ᵐ x ∂volume, x ∉ F → z x = 0 ∧ D x = 0) :
    ∃ v : ℕ → X → E, (∀ n, ContDiff ℝ ∞ (v n)) ∧ (∀ n, HasCompactSupport (v n)) ∧
      (∀ n, tsupport (v n) ⊆ O) ∧ Tendsto (fun n => eLpNorm (v n - z) 6 volume +
        eLpNorm (classicalGradient (v n) - D) 2 volume) atTop (𝓝 0) := by
  obtain ⟨v,hk,hc,ht⟩ := Sobolev.sobolev_three_approximation hw hd (Or.inl hz)
  refine ⟨fun n => b • v n,fun n => hb.smooth.smul (hc n),fun n => (hk n).smul_left,
    fun n => (tsupport_smul_subset_left b (v n)).trans hb.support,?_⟩
  have ha := ht.add (ENNReal.Tendsto.const_mul ht (.inr hb.mem_gradient.2.ne))
  rw [mul_zero,add_zero] at ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha (fun _ => zero_le) ?_
  intro n
  obtain ⟨hu,hg⟩ := hb.errors hz hd hs (hc n)
  exact (add_le_add hu hg).trans ((add_assoc _ _ _).symm.le.trans
    (add_le_add le_rfl (mul_le_mul_right le_self_add _)))

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    (A : CoreAtlas M) (i : A.Index)

theorem CoreAtlas.approximate_piece {z : X → ℝ} {D : X → X}
    (hz : MemLp z 6 volume) (hd : MemLp D 2 volume) (hw : HasWeakGradient ⊤ z D)
    (hs : ∀ x ∉ A.chart i '' tsupport (A.ζ i), z x = 0 ∧ D x = 0) :
    ∃ v : ℕ → X → ℝ, (∀ n, ContDiff ℝ ∞ (v n)) ∧ (∀ n, HasCompactSupport (v n)) ∧
      (∀ n, tsupport (v n) ⊆ (A.chart i).target) ∧
      Tendsto (fun n => eLpNorm (v n - z) 6 volume +
        eLpNorm (classicalGradient (v n) - D) 2 volume) atTop (𝓝 0) := by
  obtain ⟨_,hb⟩ := A.chart_cutoff i
  exact hb.approximate hz hd hw (.of_forall hs)

end Curvature.Weighted.Elliptic
