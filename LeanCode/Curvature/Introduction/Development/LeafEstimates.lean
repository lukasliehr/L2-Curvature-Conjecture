import Curvature.DivCurl.LeafRecovery
import Curvature.Introduction.Development.CurvatureContinuity
import Curvature.Introduction.Development.LeafData
import Curvature.Introduction.Development.Observer
import Curvature.Introduction.Development.Slabs.Basic

/-!
# Uniform intrinsic orders on arbitrary sets of times

Corollary 135.15, `st:a21-intrinsic-recovery:interval`. The pointwise
proof uses one complete leaf at a time, with the same numerical bound.
In particular it works for a singleton and at either attained cap.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)
open DivCurl.MaximalVacuum (leafCost leafCost_nonneg)

local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

attribute [local instance] Temporal.Space.leaf_countable

theorem WSize_eq (s : J) (i : ℕ) :
    (d.maximal_vacuum s).WSize b₀ i 2 = d.space.observerSize s i := by
  let h := d.maximal_vacuum s
  rw [DivCurl.MaximalVacuum.WSize,IsRiemannian.scalarLp_univ]
  exact eLpNorm_completion_eq (μ := d.volume s)
    (h.continuous_WLength i).aestronglyMeasurable 2

theorem WSize_sum (s : J) (m : ℕ) :
    ∑ i ∈ Finset.range (m+1), (d.maximal_vacuum s).WSize b₀ i 2 = d.H s m :=
  Finset.sum_congr rfl fun i _ => d.WSize_eq s i

theorem second_mem_iff (s : J) :
    (d.maximal_vacuum s).kMemL2 b₀ ↔ eLpNorm (d.secondLength s) 2 (d.volume s) < ⊤ := by
  let h := d.maximal_vacuum s
  rw [DivCurl.MaximalVacuum.kMemL2_iff_finite,IsRiemannian.tensorLp,IsRiemannian.scalarLp_univ]
  exact iff_of_eq (congrArg (· < ⊤) (eLpNorm_completion_eq (μ := d.volume s)
    h.continuous_kLength.aestronglyMeasurable 2))

variable {K B ν : ℝ} {m : ℕ} {U : Set J}

theorem recovery_at (ha : d.Admissible) (hK : 0 ≤ K) (hB : 0 ≤ B) (hv : 0 < ν)
    (s : J) (h₀ : d.H s 0 ≤ ENNReal.ofReal K) (hvol : ENNReal.ofReal ν ≤ d.radius s)
    (hw : d.H s m ≤ ENNReal.ofReal B) :
    (d.datum s).P m ≤ ENNReal.ofReal (leafCost m K B hv) ∧
    (1 ≤ m → ∀ x, d.secondLength s x ≤ leafCost m K B hv) := by
  let h := d.maximal_vacuum s
  letI : ConnectedSpace (Leaf J.toDomain t s) :=
    (d.slice s).surjective.connectedSpace (d.slice s).continuous
  obtain ⟨c⟩ := d.leaf_cutoffs s
  have hk := (d.second_mem_iff s).mpr ((d.curvature_continuity ha).2.2 s)
  rw [d.datum_P]
  refine h.leaf_recovery hK hB hv (d.complete s) c hvol
    ((h.kMemL2_iff_finite b₀).mp hk) ?_ ?_
  · exact (d.WSize_eq s 0).trans_le ((d.space.H_zero s).symm.trans_le h₀)
  · exact (d.WSize_sum s m).trans_le hw

/-- The order-zero value of the bound is exactly 11 K. -/
theorem recovery_on (ha : d.Admissible) (hK : 0 ≤ K) (hB : 0 ≤ B) (hv : 0 < ν)
    (hl : ∀ s ∈ U, d.H s 0 ≤ ENNReal.ofReal K ∧ ENNReal.ofReal ν ≤ d.radius s)
    (hh : ∀ s ∈ U, d.H s m ≤ ENNReal.ofReal B) :
    ∀ s ∈ U, (d.datum s).P m ≤ ENNReal.ofReal (leafCost m K B hv) ∧
      (1 ≤ m → ∀ x, d.secondLength s x ≤ leafCost m K B hv) :=
  fun s hs => d.recovery_at ha hK hB hv s (hl s hs).1 (hl s hs).2 (hh s hs)

theorem recovery_all (ha : d.Admissible) (hK : 0 ≤ K) (hv : 0 < ν)
    (hl : ∀ s ∈ U, d.H s 0 ≤ ENNReal.ofReal K ∧ ENNReal.ofReal ν ≤ d.radius s)
    (hh : ∀ m : ℕ, 1 ≤ m → ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ U, d.H s m ≤ ENNReal.ofReal B) :
    ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ U, (d.datum s).P m ≤ ENNReal.ofReal A := by
  intro m
  have hx : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ U, d.H s m ≤ ENNReal.ofReal B := by
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · exact ⟨K,hK,fun s hs => (hl s hs).1⟩
    exact hh m hm
  obtain ⟨B,hB,h⟩ := hx
  exact ⟨leafCost m K B hv,leafCost_nonneg m hK B hv,fun s hs =>
    (d.recovery_on ha hK hB hv hl h s hs).1⟩

end Curvature.Development
