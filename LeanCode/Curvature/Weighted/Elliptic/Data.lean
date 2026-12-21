import Curvature.Weighted.Elliptic.Geometry
import Curvature.Weighted.Elliptic.Operator.Basic
import Curvature.WaveAtlas.Atlas.Bounds

/-!
# Data for the fixed-atlas Jacobi estimates

Definition 16.34 (`st:fd016-2:data`). Keep the one-end atlas,
ellipticity and all four bounds fixed as the smooth pairs vary.
The exterior order-one metric test differentiates all nine entries
and uses the unweighted multi-index norm on the resulting array.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix)
local notation "I" => 𝓘(ℝ, X)

structure JacobiData (M : Type*) [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold I ∞ M] [ConnectedSpace M] [T2Space M] [SecondCountableTopology M] where
  core : CoreAtlas M
  oneEnd : core.ne = 1
  Λ : ℝ
  B : ℝ
  L₁ : ℝ
  L₂ : ℝ
  K₀ : ℝ
  one : 1 ≤ Λ
  size_nonneg : 0 ≤ B
  first_nonneg : 0 ≤ L₁
  second_nonneg : 0 ≤ L₂
  value_nonneg : 0 ≤ K₀

namespace JacobiData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    (D : JacobiData M) {g k : BilinearField I M} {hg : IsRiemannian I g}

abbrev index : Fin D.core.ne := ⟨0,D.core.count⟩
abbrev endChart := D.core.ends D.index

theorem index_eq (i : Fin D.core.ne) : i = D.index := by
  apply Fin.ext
  change i.val = 0
  have := D.oneEnd
  omega

def endSize (g k : BilinearField I M) :=
  weightedNorm (exterior D.core.R₀) 2 (-1/2) (fun x => metricMatrix D.endChart g x - 1) +
  unweightedNorm (exterior D.core.R₀) 2 (WaveAtlas.derivative D.endChart g) +
  weightedNorm (exterior D.core.R₀) 1 (-3/2) (WaveAtlas.array D.endChart k) +
  unweightedNorm (exterior D.core.R₀) 2 (WaveAtlas.array D.endChart k)

def coreSize (g k : BilinearField I M) (i : Fin D.core.nc) :=
  unweightedNorm (ball 3) 3 (fun x => metricMatrix (D.core.cores i) g x - 1) +
  unweightedNorm (ball 3) 2 (WaveAtlas.array (D.core.cores i) k)

def secondLength (g : BilinearField I M) (q : D.core.Index) (x : X) :=
  √(∑ i, ∑ j, ‖RicciCoordinates.hess (metricMatrix (D.core.chart q) g) x i j‖^2)

/-- Membership in the class of pairs. No vacuum or constraint condition is imposed. -/
structure Member {g : BilinearField I M} (hg : IsRiemannian I g) (k : BilinearField I M) : Prop where
  regular : Atlas.SmoothEntries Initial.basis k
  symmetric : ∀ p : M, ∀ v w, k p v w = k p w v
  comparison : ∀ q : D.core.Index,
    Green.Comparison g (D.core.chart q) (D.core.chart q).source D.Λ
  end_bound : D.endSize g k ≤ ENNReal.ofReal D.B
  core_bound : ∀ i, D.coreSize g k i ≤ ENNReal.ofReal D.B
  first : ∀ q, ∀ x ∈ (D.core.chart q).target,
    √(∑ i, ‖RicciCoordinates.part i (metricMatrix (D.core.chart q) g) x‖^2) ≤ D.L₁
  second : ∀ q, ∀ x ∈ (D.core.chart q).target, D.secondLength g q x ≤ D.L₂
  value : ∀ q, ∀ x ∈ (D.core.chart q).target, ‖WaveAtlas.array (D.core.chart q) k x‖ ≤ D.K₀

variable {D} (h : D.Member hg k)

namespace Member

include h in
theorem end_metric :
    (∑ i, weightedNorm (exterior D.core.R₀) 2 (-1/2)
      (fun x => metricMatrix (D.core.ends i) g x - 1)) ≤ ENNReal.ofReal D.B := by
  rw [Finset.sum_eq_single D.index]
  · exact le_self_add.trans (le_self_add.trans (le_self_add.trans h.end_bound))
  · exact fun i _ hi => (hi (D.index_eq i)).elim
  · simp

def atlas : AtlasData hg where
  toCoreAtlas := D.core
  Λ := D.Λ
  one := D.one
  end_comparison i := h.comparison (.inl i)
  core_comparison i := h.comparison (.inr i)
  decay := h.end_metric.trans_lt ENNReal.ofReal_lt_top

theorem Qg_bound : h.atlas.Qg ≤ ENNReal.ofReal D.B := h.end_metric

theorem Ge_bound : h.atlas.Ge ≤ ENNReal.ofReal D.L₁ := by
  refine iSup_le fun i => iSup_le fun x => iSup_le fun hx =>
    ENNReal.ofReal_le_ofReal (h.first (.inl i) x ?_)
  exact (D.core.end_mem i).mpr ((by linarith [D.core.radius] : D.core.R₀ < 2*D.core.R₀).trans hx)

theorem Gc_bound : h.atlas.Gc ≤ ENNReal.ofReal D.L₁ := by
  refine iSup_le fun i => iSup_le fun x => iSup_le fun hx =>
    ENNReal.ofReal_le_ofReal (h.first (.inr i) x ?_)
  change x ∈ (D.core.cores i).target
  rw [D.core.core_target]
  exact Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 3) hx

theorem Bg_bound : h.atlas.Bg ≤ ENNReal.ofReal (2*D.L₁) := by
  rw [two_mul, ENNReal.ofReal_add D.first_nonneg D.first_nonneg]
  exact add_le_add h.Ge_bound h.Gc_bound

include h in
theorem end_k :
    MemWeighted (exterior D.core.R₀) 1 (-3/2) (WaveAtlas.array D.endChart k) ∧
    weightedNorm (exterior D.core.R₀) 1 (-3/2) (WaveAtlas.array D.endChart k) ≤ ENNReal.ofReal D.B := by
  have hb : weightedNorm (exterior D.core.R₀) 1 (-3/2) (WaveAtlas.array D.endChart k) ≤
      ENNReal.ofReal D.B := le_add_self.trans (le_self_add.trans h.end_bound)
  have hc := WaveAtlas.array_smooth (D.core.end_atlas D.index) h.regular
  rw [D.core.end_target] at hc
  exact ⟨⟨classical_localSobolev (hc.of_le (by simp)),hb.trans_lt ENNReal.ofReal_lt_top⟩,hb⟩

end Member

abbrev potential (hg : IsRiemannian I g) (k : BilinearField I M) := Initial.normSq hg k

/-- The order-two expression in the chart, interpreted a.e. on its target. -/
abbrev jacobi (hg : IsRiemannian I g) (k : BilinearField I M) (c : OpenPartialHomeomorph M X)
    (u : M → ℝ) : X → ℝ := Operator.localJ g (potential hg k) u c

end JacobiData
end Curvature.Weighted.Elliptic
