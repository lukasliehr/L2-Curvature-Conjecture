import Curvature.Weighted.Elliptic.Critical.Absorb
import Curvature.Weighted.Elliptic.Critical.Compact
import Curvature.Weighted.Elliptic.Critical.Outer
import Curvature.Weighted.Elliptic.Critical.Unique

/-!
# Weighted recovery for the energy solution

Theorem 16.25(2)–(3). Combine the estimates for the actual
partition pieces. The remaining metric dependence is explicit
through Λ and the recovery constant on the indicated buffers.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix volumeMeasure)
open Harmonic.Buffered (symbols)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

namespace CoreAtlas
variable (A : CoreAtlas M) (Λ R : ℝ) (C : ℝ≥0∞)

def recoveryFactor := 14 * (A.compactCost Λ R C + AtlasData.outerCost Λ)

def inverseFactor := ∑ _ : A.Index, A.recoveryFactor Λ R C

theorem inverseFactor_finite {C : ℝ≥0∞} (hC : C < ⊤) : A.inverseFactor Λ R C < ⊤ :=
  ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.mul_lt_top (by norm_num)
    (ENNReal.add_lt_top.mpr ⟨A.compactCost_finite Λ R hC,AtlasData.outerCost_finite _⟩)

def inverseCost := 1 + (A.inverseFactor Λ R C).toReal

theorem inverseCost_one : 1 ≤ A.inverseCost Λ R C := le_add_of_nonneg_right ENNReal.toReal_nonneg

end CoreAtlas

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M]
    (A : AtlasData hg) {V f : M → ℝ} {R : ℝ} {C : ℝ≥0∞} {b : A.Energy}

theorem compactData_finite (hf : A.EnergySource f) (b : A.Energy) :
    A.compactData f b < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hf.2,enorm_lt_top⟩,enorm_lt_top⟩

theorem compactData_bound (hsol : A.EnergySolution V f b) :
    (A.compactData f b).toReal ≤ (1 + A.Hg + A.Sg*A.Hg) * A.sourceSize f := by
  obtain ⟨he,hv⟩ := A.solution_bounds hsol
  have hf := hsol.source
  rw [compactData,ENNReal.toReal_add (ENNReal.add_lt_top.mpr ⟨hf.2,enorm_lt_top⟩).ne
    enorm_lt_top.ne,ENNReal.toReal_add hf.2.ne enorm_lt_top.ne,toReal_enorm,Lp.enorm_def,← Lp.norm_def,
    add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add le_rfl he) hv

variable (hV : A.Potential V) (hR : A.R₀ ≤ R) (ha : 7*A.error V R ≤ 1/2)
    (hC : A.RecoveryBound V R C) (hsol : A.EnergySolution V f b)
include hV hR ha hC hsol

theorem end_estimate (i : Fin A.ne) :
    ellipticNorm 2 (-1/2) (A.scalarPiece b.value (.inl i)) ≤
      A.recoveryFactor A.Λ R C * A.compactData f b := by
  have hz := A.scalarPiece_local (hsol.local_two hV) (.inl i)
  have hr := A.radius_pos.trans_le hR
  apply Critical.exhaust hr hz
  intro L hL
  have hl : 0 < L := by linarith
  have hh := A.absorb_end i hV hR ha (truncate_mem hl hz)
  rw [Critical.truncate_laplace hl (by linarith : 2*R < L) hz] at hh
  rw [CoreAtlas.recoveryFactor,mul_assoc,add_mul]
  exact hh.trans (mul_le_mul_right (add_le_add (A.compact_end hV hR hC hsol i)
    (A.outer_bound i hV hR ha hsol hL)) _)

theorem scalar_estimate :
    A.scalarNorm 2 (-1/2) b.value ≤ A.inverseFactor A.Λ R C * A.compactData f b := by
  let D := A.recoveryFactor A.Λ R C * A.compactData f b
  have hh (q : A.Index) : A.pieceSq 2 (-1/2) q (A.scalarPiece b.value q) ≤ D^2 := by
    cases q with
    | inl i =>
      have he := (ordered_weight_comparison
        (A.scalarPiece_local (hsol.local_two hV) (.inl i)) (-1/2)).1.trans
          (A.end_estimate hV hR ha hC hsol i)
      have hp := pow_le_pow_left₀ zero_le he 2
      rw [weightedNorm_sq] at hp
      exact hp
    | inr j =>
      have hc : A.compactCost A.Λ R C ≤ A.recoveryFactor A.Λ R C :=
        le_self_add.trans (le_mul_of_one_le_left zero_le (by norm_num : (1:ℝ≥0∞) ≤ 14))
      have he := pow_le_pow_left₀ zero_le ((A.compact_core hV hR hC hsol j).trans
        (mul_le_mul_left hc (A.compactData f b))) 2
      rw [one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero] at he
      exact he
  apply le_of_sq_eNorm
  rw [CoreAtlas.scalarNorm,A.partitionNorm_sq,CoreAtlas.partitionSq,
    CoreAtlas.inverseFactor,Finset.sum_mul]
  exact (Finset.sum_le_sum (fun i _ => hh i)).trans
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => zero_le))

theorem recovered :
    A.MemScalar 2 (-1/2) b.value ∧
    (A.scalarNorm 2 (-1/2) b.value).toReal ≤
      A.inverseCost A.Λ R C * (1+A.Hg+A.Sg*A.Hg) * A.sourceSize f := by
  have hb := A.scalar_estimate hV hR ha hC hsol
  have ht := ENNReal.mul_lt_top (A.inverseFactor_finite A.Λ R hC.finite)
    (A.compactData_finite hsol.source b)
  refine ⟨⟨hsol.local_two hV,hb.trans_lt ht⟩,(ENNReal.toReal_mono ht.ne hb).trans ?_⟩
  rw [ENNReal.toReal_mul,mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (A.compactData_bound hsol)
    ENNReal.toReal_nonneg (zero_le_one.trans (A.inverseCost_one _ _ _))

end AtlasData
end Curvature.Weighted.Elliptic
