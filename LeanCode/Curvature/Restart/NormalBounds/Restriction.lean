import Curvature.Restart.NormalBounds.Chart
import Curvature.Weighted.WeakCalculus.Infinity

/-!
# Restriction and the two derivative norms

The derivative sum from the fixed normal charts bounds the square
sum of the restart norms. Restriction uses the same a.e. weak
derivative on the smaller region.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.NormalBounds

open Harmonic (X metricMatrix volumeMeasure)
open ClassicalLapse (Ω Atlas Family EndData InitialCharts arrayConstant)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

open Weighted (JetIndex derivative LocalSobolev MemSobolev)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {D D' : Region} {q : ℕ}

theorem slot_mem (hu : MemW D q 2 u) (α : JetIndex q) :
    MemLp (derivative D α.val u) 2 (vol D) :=
  ⟨(Sobolev.HasWeakDeriv.target (hu.2.1 α)).aestronglyMeasurable,
    ENNReal.sum_lt_top.mp hu.2.2 α (Finset.mem_univ _)⟩

theorem local_of_mem (hu : MemW D q 2 u) : LocalSobolev D q u := by
  have hh (α : JetIndex q) : Weighted.LocalL2 D (derivative D α.val u) :=
    fun _ h _ => (slot_mem hu α).mono_measure (Measure.restrict_mono_set _ h)
  exact ⟨by simpa using hh (Weighted.zeroIndex q),fun α => ⟨_,hh α,hu.2.1 α⟩⟩

theorem square_le (D : Region) (q : ℕ) (u : X → E) :
    unweightedNorm D q u ≤ Wnorm D q 2 u := by
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.unweightedNorm_sq,Weighted.unweightedSq,Wnorm]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => zero_le

variable [CompleteSpace E]

theorem smaller_weak (hu : MemW D q 2 u) (hs : D' ≤ D) :
    MemSobolev D' q u ∧ unweightedNorm D' q u ≤ Wnorm D q 2 u := by
  have hh := local_of_mem hu
  have he : Wnorm D' q 2 u ≤ Wnorm D q 2 u := by
    refine Finset.sum_le_sum fun α _ => ?_
    rw [eLpNorm_congr_ae (hh.derivative_restrict hs (Weighted.mem_indices.mp α.property))]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hs)
  have he' := (square_le D' q u).trans he
  exact ⟨⟨hh.restrict hs,he'.trans_lt hu.2.2⟩,he'⟩

end Curvature.Restart.NormalBounds
