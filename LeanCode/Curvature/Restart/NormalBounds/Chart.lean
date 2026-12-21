import Curvature.ClassicalLapse.InitialCharts.Basic
import Curvature.ClassicalLapse.SmoothArrays
import Curvature.Restart.Norms

/-!
# Common bounds on the smaller normal charts

Step 2 of Lemma 133.16. There is one control sequence for the
metric derivative, second form, and lapse differential together.
Each target is retained as an open set for the weak derivatives.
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

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}

structure ChartBound (A : Atlas M N) (g k : BilinearField I M)
    (n : M → ℝ) (U : ℕ → ℝ) : Prop where
  nonneg : ∀ q, 0 ≤ U q
  smooth : ∀ i, ContDiffOn ℝ ∞ (A.form g i) (Ω i) ∧ ContDiffOn ℝ ∞ (A.form k i) (Ω i) ∧
    ContDiffOn ℝ ∞ (A.scalar n i) (Ω i)
  mem : ∀ q i, MemW (Ω i) q 2 (A.first g i) ∧ MemW (Ω i) q 2 (A.form k i) ∧
    MemW (Ω i) q 2 (A.df n i)
  size : ∀ q i, Wnorm (Ω i) q 2 (A.first g i) + Wnorm (Ω i) q 2 (A.form k i) +
    Wnorm (Ω i) q 2 (A.df n i) ≤ ENNReal.ofReal (U q)
  pointwise : ∀ m i, ∀ x ∈ Ω i,
    ‖D m (A.first g i) x‖ + ‖D m (A.form k i) x‖ + ‖D m (A.df n i) x‖ ≤
      3^((m:ℝ)/2) * arrayConstant * U (m+2)

namespace ChartBound

variable {A : Atlas M N} {g k : BilinearField I M} {n : M → ℝ} {U : ℕ → ℝ}
    (h : ChartBound A g k n U)
include h

theorem first_smooth (i : Fin (N+1)) :
    ContDiffOn ℝ ∞ (A.first g i) (Ω i) :=
  (contDiffOn_piLp 2).mpr fun _ =>
    (((h.smooth i).1.fderiv_of_isOpen (Ω i).isOpen (by simp))).clm_apply contDiffOn_const

theorem df_smooth (i : Fin (N+1)) :
    ContDiffOn ℝ ∞ (A.df n i) (Ω i) :=
  (contDiffOn_piLp 2).mpr fun _ =>
    (((h.smooth i).2.2.fderiv_of_isOpen (Ω i).isOpen (by simp))).clm_apply contDiffOn_const

end ChartBound

end Curvature.Restart.NormalBounds
