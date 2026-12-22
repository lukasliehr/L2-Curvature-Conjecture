import Curvature.Optical.Hodge.Setting.Parallel
import Curvature.Optical.Hodge.Setting.Coordinates

/-!
# Transported Hodge geometry and the parallel frame

Definition `st:hodge:setting`(1)–(4). The skew matrix calculation
holds in any smooth orthonormal pair. The extra orientation and
parallelism assumptions are recorded separately by `Setting`.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Sharp.Frame (Basis₂)
open SectionCurl.Commutator (strip D T timeVector D_congr D_const)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X}

local notation "W" => ClosedData.cylinder 0 s X
local notation "J₀" => Time.Domain.closedInterval G.d.lt

def timeMatrix (e : ℝ → X → Basis₂) (z : ℝ × X) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => G.γ z (e z.1 z.2 i) (timeVector J₀ G.γ (fun y => e y.1 y.2 j) z)

variable {e : ℝ → X → Basis₂} (hs : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × X => e z.1 z.2 i) (ClosedData.cylinder 0 s X))
    (ho : ∀ t ∈ Icc 0 s, ∀ y i j, G.γ (t,y) (e t y i) (e t y j) = if i = j then 1 else 0)

include hs ho

theorem time_skew (hz : z ∈ W) (i j : Fin 2) :
    G.timeMatrix e z i j = -G.timeMatrix e z j i := by
  let V := fun i : Fin 2 => fun y : ℝ × X => e y.1 y.2 i
  have he : EqOn (fun y => G.γ y (V i y) (V j y)) (fun _ => if i = j then 1 else 0)
      (strip J₀) := fun y hy => ho _ hy.1 y.2 i j
  have hm := G.P.commutator_metric.metric_pair (V := V i) («W» := V j) (hs i) (hs j) hz
  rw [D_congr T (J := J₀) hz he,D_const,G.P.γ_symm (G.on_face hz)] at hm
  exact eq_neg_of_add_eq_zero_right hm.symm

theorem time_trace (hz : z ∈ W) : (G.timeMatrix e z).trace = 0 := by
  have he (i) := G.time_skew hs ho hz i i
  refine Finset.sum_eq_zero fun i _ => ?_
  change G.timeMatrix e z i i = 0
  linarith only [he i]

end Curvature.Optical.Hodge.Geometry
