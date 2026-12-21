import Curvature.Restart.NormalBounds.Chart
import Curvature.WaveAtlas.Atlas.Bounds
import Curvature.Weighted.Anchored.Arrays
import Curvature.Weighted.WeakCalculus.Infinity

/-!
# Changing the representation of the initial end arrays

The Cartesian metric and form each retain all nine entries. The
matrix representative has the Frobenius norm. Passing to the
smaller exterior can only lower the weighted norm.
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

open Weighted (MemWeighted weightedNorm exterior)
open Weighted.Anchored (matrixBasis matrix_entry)

local instance : InnerProductSpace ℝ (RicciCoordinates.Mat 3) :=
  Harmonic.InteriorHessian.frobeniusInner 3

theorem matrix_mem {u : X → RicciCoordinates.Mat 3} {v : X → MatArray}
    {q : ℕ} {a : ℝ} {D : Region} (he : ∀ x i j, u x i j = v x (i,j))
    (hm : MemWeighted D q a v) : MemWeighted D q a u := by
  apply (Weighted.memWeighted_iff_coordinates matrixBasis).mpr
  rintro ⟨i,j⟩
  have hh := (Weighted.memWeighted_iff_coordinates
    (EuclideanSpace.basisFun (Fin 3 × Fin 3) ℝ)).mp hm (i,j)
  simp only [matrix_entry,he]
  simpa only [Weighted.coordinate_apply,EuclideanSpace.basisFun_repr] using! hh

theorem weighted_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : X → E} {D D' : Region} {q : ℕ} {a : ℝ}
    (hu : MemWeighted D q a u) (hs : D' ≤ D) :
    weightedNorm D' q a u ≤ weightedNorm D q a u := by
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.weightedNorm_sq,Weighted.weightedNorm_sq,Weighted.normSq,Weighted.normSq]
  refine Finset.sum_le_sum fun α _ => pow_le_pow_left₀ zero_le ?_ 2
  rw [eLpNorm_congr_ae (hu.1.weightedPartial_restrict hs α)]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hs)

variable {D : MaximalData} (H : EndData D)

theorem initial_g
    (hω : MemWeighted (exterior H.R) 2 (-1/2) (WaveAtlas.deviation H.Φ D.g)) :
    MemWeighted (exterior H.R) 2 (-1/2) (metricMatrix H.Φ D.g - 1) := by
  refine matrix_mem ?_ hω
  intro x i j
  rw [Pi.sub_apply,Pi.one_apply,Matrix.sub_apply,Matrix.one_apply]
  rfl

theorem initial_k (hk : MemWeighted (exterior H.R) 1 (-3/2) (WaveAtlas.array H.Φ D.k)) :
    MemWeighted (exterior H.R) 1 (-3/2) (metricMatrix H.Φ D.k) :=
  matrix_mem (fun _ _ _ => rfl) hk

theorem inner_sub : exterior (2*H.R) ≤ exterior H.R :=
  fun _ hx => (lt_trans (by linarith [H.pos] : H.R < 2*H.R) hx)

end Curvature.Restart.NormalBounds
