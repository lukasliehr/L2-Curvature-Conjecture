import Curvature.Weighted.Elliptic.CentralEmbedding.Bounds
import Curvature.Weighted.Elliptic.CentralEmbedding.Decay
import Curvature.Weighted.Elliptic.Completion.Realization

/-!
# Embedding at the central weight

Lemma `st:weighted-elliptic-b:central-embedding`. The cost is defined
before the metric and uses only the fixed chart data and comparison
parameter. Realization in the energy completion holds for any choice
of Sobolev bound.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Hilbert.ManifoldEnergy (SobolevBound Space covector)

namespace CoreAtlas
variable (A : CoreAtlas M)

def centralCost (Λ : ℝ) :=
  A.heightCost (-1/2) (by norm_num) + A.valueCost Λ +
    A.gradientCost Λ 2 + A.gradientCost Λ 4 + A.gradientCost Λ 6 + 1

theorem centralCost_pos (Λ : ℝ) : 0 < A.centralCost Λ :=
  zero_lt_one.trans_le le_add_self

theorem centralCost_finite (Λ : ℝ) : A.centralCost Λ < ⊤ := by
  unfold centralCost
  simp only [ENNReal.add_lt_top]
  exact ⟨⟨⟨⟨⟨A.heightCost_finite _ _,A.valueCost_finite Λ⟩,A.gradientCost_finite Λ 2⟩,
    A.gradientCost_finite Λ 4⟩,A.gradientCost_finite Λ 6⟩,ENNReal.one_lt_top⟩

end CoreAtlas

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M] (A : AtlasData hg) {u : M → ℝ} {S : ℝ}

def centralNorm (u v : M → ℝ) :=
  A.height (-1/2) v + eLpNorm u 6 A.μ +
    eLpNorm (Green.covectorLength g (A.differential u)) 2 A.μ +
    eLpNorm (Green.covectorLength g (A.differential u)) 4 A.μ +
    eLpNorm (Green.covectorLength g (A.differential u)) 6 A.μ

theorem central_embedding (hu : A.MemScalar 2 (-1/2) u) :
    ∃! v : M → ℝ, Continuous v ∧ v =ᵐ[A.μ] u ∧
      A.centralNorm u v ≤ A.centralCost A.Λ * A.scalarNorm 2 (-1/2) u ∧
      ∀ i, Tendsto (A.weightedTail (-1/2) v i) atTop (𝓝 0) := by
  have hd : (-1/2:ℝ) ∈ Ico (-1/2) 0 := ⟨le_rfl,by norm_num⟩
  obtain ⟨_,_,hb⟩ := A.continuous_bound hg hd
  obtain ⟨v,⟨hv,he,_⟩,_⟩ := hb hu
  refine ⟨v,⟨hv,he,?_,A.weighted_decay le_rfl hu hv he⟩,fun w hw =>
    CoreAtlas.continuous_unique hw.1 hv (hw.2.1.trans he.symm)⟩
  rw [CoreAtlas.centralCost,add_mul,add_mul,add_mul,add_mul,add_mul]
  exact (add_le_add (add_le_add (add_le_add
    (add_le_add (A.height_bound hd hu hv he) (A.value_six hu))
      (A.derivative_norm hu (p := 2) (by simp))) (A.derivative_norm hu (p := 4) (by simp)))
        (A.derivative_norm hu (p := 6) (by simp))).trans le_self_add

theorem central_mem_six (hu : A.MemScalar 2 (-1/2) u) : MemLp u 6 A.μ :=
  ⟨hu.1.measurable hg,(A.value_six hu).trans_lt
    (ENNReal.mul_lt_top (A.valueCost_finite _) hu.2)⟩

theorem central_mem_derivative (hu : A.MemScalar 2 (-1/2) u)
    {p : ℝ≥0∞} (hp : p ∈ ({2,4,6} : Set ℝ≥0∞)) :
    MemLp (Green.covectorLength g (A.differential u)) p A.μ :=
  ⟨A.derivative_measurable hu.1,(A.derivative_norm hu hp).trans_lt
    (ENNReal.mul_lt_top (A.gradientCost_finite _ _) hu.2)⟩

theorem central_energy (h : SobolevBound hg S) (hu : A.MemScalar 2 (-1/2) u) :
    ∃ b : Space h, ⇑b.value =ᵐ[A.μ] u ∧ (∀ᵐ p ∂A.μ, covector b p = A.differential u p) ∧
      ‖b‖ = (eLpNorm (Green.covectorLength g (A.differential u)) 2 A.μ).toReal :=
  A.realize h (A.central_mem_six hu) (A.weak_differential ⟨le_rfl,by norm_num⟩ hu)
    (A.central_mem_derivative hu (by simp))

end AtlasData
end Curvature.Weighted.Elliptic
