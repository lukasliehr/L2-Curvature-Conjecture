import Curvature.Coulomb.TimeRecord.Regularity
import Curvature.LowReference.TimeWindow.RunningNorm
import Curvature.Strategy.NormalGraph.CollarArrays

/-!
# Slice norms of the slab along the paths of the regularity record

For `st:fd180-3:bulk-terms` and `st:low-reference:time-window:bootstrap`. In the original normal
labels every slice norm of a scalar field on the slab is a norm for the one measure `ρ₀ dx` of the
initial leaf, at all times including both caps. A comparison of the initial metric with constant
`Λ` gives `Λ^{-3/2} ≤ ρ₀ ≤ Λ^{3/2}`. So for every array with a continuous path in `L^p(dx)` the
slice norms are finite, bounded and continuous on the closed interval.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal NNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.TimeWindow

open Bel (ChartPoint)
open Connection.Temporal (interPath_iff)
open Coulomb.TimeRecord (ArrayMeet ArrayPath SpatialRecord TemporalRecord)
open Coulomb.Window (LpPath densityMeasure)
open Harmonic (X)
open Optical.Lapse (Framed slab)
open Strategy (Pair Slab)

universe u

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

section Measure

variable (S : Slab.{u}) (Ψ : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero)

/-- The volume density `ρ₀ = √det g(0)` of the initial leaf in the labels. -/
def initialDensity (x : X) : ℝ := (S.framed Ψ).density (0,x)

/-- Every slice norm is a norm for the measure `ρ₀ dx` in the labels. -/
theorem slice_labels (q : ℝ≥0∞) (f : S.M → ℝ) (u : ℝ) : S.slice q f u =
    eLpNorm (fun x : X => f (S.coords Ψ (u,x))) q (densityMeasure (initialDensity S Ψ)) := by
  have h := S.framed_leaf Ψ S.zero
  have he := (S.labels Ψ S.zero).toHomeomorph.measurableEmbedding.eLpNorm_map_measure
    (μ := (S.framed Ψ).leaf S.zero) (p := q) (f := S.labels Ψ S.zero)
    (g := fun z : S.Leaf S.zero => f (S.X (u,z)))
  have h₁ : (fun z : S.Leaf S.zero => f (S.X (u,z))) ∘ S.labels Ψ S.zero =
      fun x : X => f (S.coords Ψ (u,x)) :=
    funext fun x => congrArg (fun z => f (S.X (u,z))) (S.labels_zero Ψ x)
  rw [h₁] at he
  rw [Slab.slice,← h.map_eq]
  exact he

variable {Λ : ℝ}

/-- A comparison of the initial metric with the Euclidean one bounds the density. -/
theorem density_mem (hΛ : 1 ≤ Λ) (h : ∀ x v : X, Λ⁻¹ * ‖v‖ ^ 2 ≤ (S.framed Ψ).g (0,x) v v ∧
    (S.framed Ψ).g (0,x) v v ≤ Λ * ‖v‖ ^ 2) (x : X) :
    initialDensity S Ψ x ∈ Icc (Λ ^ (-(3 / 2 : ℝ))) (Λ ^ (3 / 2 : ℝ)) := by
  have h₀ : (0:ℝ) ∈ Icc 0 S.τ := left_mem_Icc.mpr S.positive.le
  have H := MetricWeights.matrix_bounds ((S.framed Ψ).leaf_riemannian h₀) hΛ h x
  rw [MetricWeights.weight,← Strategy.NormalGraph.metricArray_matrix] at H
  rw [show (-(3 / 2 : ℝ)) = -(3:ℝ)/2 by ring]
  exact ⟨H.1,H.2.1⟩

end Measure

section Arrays

variable {S : Slab.{u}} (Ψ : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) {ι : Type*} [Fintype ι]
    {U : ι → S.M → ℝ} {W : ι → ChartPoint → ℝ} {Λ : ℝ}

/-- `W` is the array `U` in the labels. -/
def InLabels (U : ι → S.M → ℝ) (W : ι → ChartPoint → ℝ) : Prop :=
  ∀ a, ∀ z ∈ slab S.τ, W a z = U a (S.coords Ψ z)

variable {Ψ}

theorem InLabels.length (h : InLabels Ψ U W) {z : ChartPoint} (hz : z ∈ slab S.τ) :
    S.len U (S.coords Ψ z) = ‖arrayField W z‖ := by
  rw [EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => ?_)
  rw [arrayField_apply,h a z hz,Real.norm_eq_abs,sq_abs]

/-- The slice norm of the length of an array is the norm of its array in the labels. -/
theorem InLabels.slice (h : InLabels Ψ U W) (q : ℝ≥0∞) {u : ℝ} (hu : u ∈ Icc 0 S.τ) :
    S.slice q (S.len U) u =
      eLpNorm (fun x : X => arrayField W (u,x)) q (densityMeasure (initialDensity S Ψ)) := by
  rw [slice_labels S Ψ]
  refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (S.len_nonneg _ _),h.length ⟨hu,mem_univ x⟩]

section Derivatives

variable (h : InLabels Ψ U W) (hU : ∀ a, SmoothScalar A₄ (U a))
include h hU

omit [Fintype ι] in
theorem InLabels.full : InLabels Ψ (S.full U) ((S.framed Ψ).full W) :=
  fun a _ hz => S.framed_D Ψ (hU a.2) (h a.2) hz a.1

omit [Fintype ι] in
theorem InLabels.grad : InLabels Ψ (S.grad U) ((S.framed Ψ).d W) :=
  fun a _ hz => S.framed_D Ψ (hU a.2) (h a.2) hz a.1.succ

omit [Fintype ι] in
theorem InLabels.time : InLabels Ψ (S.time U) ((S.framed Ψ).dt W) := fun a z hz => by
  refine Eq.trans ?_ (S.framed_D Ψ (hU a) (h a) hz 0)
  exact congrArg (fderivWithin ℝ (W a) (slab S.τ) z) ((S.framed Ψ).e_zero hz).symm

end Derivatives

theorem curvature_labels : InLabels Ψ S.R (S.framed Ψ).R := fun a _ hz => S.framed_R Ψ hz a

theorem spatial_labels : InLabels Ψ S.A (S.framed Ψ).pairs := fun _ _ hz => S.framed_conn Ψ hz _ _ _

theorem temporal_labels : InLabels Ψ S.A₀ (S.framed Ψ).pairs₀ :=
  fun _ _ hz => S.framed_conn Ψ hz _ _ _

/-- The slice norms along a continuous path in `L^p(dx)` are continuous, finite and bounded, up to
both caps. -/
theorem InLabels.path (h : InLabels Ψ U W) (hΛ : 1 ≤ Λ)
    (hg : ∀ x v : X, Λ⁻¹ * ‖v‖ ^ 2 ≤ (S.framed Ψ).g (0,x) v v ∧
      (S.framed Ψ).g (0,x) v v ≤ Λ * ‖v‖ ^ 2) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hW : ArrayPath S.τ p W) :
    ContinuousOn (S.slice p (S.len U)) (Icc 0 S.τ) ∧
      ∃ K : ℝ≥0, ∀ u ∈ Icc 0 S.τ, S.slice p (S.len U) u ≤ K := by
  obtain ⟨K,hK,hn⟩ := density_constant (E := EuclideanSpace ℝ ι)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hΛ) _) (density_mem S Ψ hΛ hg) p
  have hP := hW.of_le hK hn
  have hc : ContinuousOn (S.slice p (S.len U)) (Icc 0 S.τ) :=
    (path_continuous hp hP).congr fun u hu => h.slice p hu
  have hf (u : ℝ) (hu : u ∈ Icc 0 S.τ) : S.slice p (S.len U) u < ⊤ :=
    (h.slice p hu).trans_lt (hP.finite u hu)
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr S.positive.le) hc
  refine ⟨hc,(S.slice p (S.len U) u).toNNReal,fun r hr => ?_⟩
  rw [ENNReal.coe_toNNReal (hf u hu).ne]
  exact hm hr

end Arrays

end Curvature.LowReference.TimeWindow
