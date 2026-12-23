import Curvature.LowReference.Prefix.Elliptic
import Curvature.LowReference.Prefix.Prefix
import Curvature.LowReference.Prefix.RemainderNorms
import Curvature.Optical.Lapse.Potential.Low
import Curvature.ProductSlab.ShortWave.Window
import Curvature.ProductSlab.WaveTransfer.Chart
import Curvature.Recovery.Budgets.ClassPaths

/-!
# The paths of the potential in the common graph

For `st:fd180-2:remainder`. Each independent entry `U` of the potential of a record has a continuous
path `(U,TU)` in the common graph, at every graph weight. The graph norm of the common chart on a
leaf is the sum of `‖∇²U‖₂`, `‖dTU‖₂` and the weight times `‖dU‖₂` on this leaf, so the sum over
the 18 entries is controlled by the leaf norms of the arrays `∇²B`, `dTB` and `dB`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord

open Angular (Space)
open Bel (ChartPoint)
open Initial.Annulus (Parameters)
open Optical.Lapse
open Optical.Lapse.Fields (leafSize_mono)
open Optical.Lapse.Framed (len)
open Optical.NormalizedPhase.Interval
open ProductSlab (CommonChart RealPath Window chartWeight)
open Restart.Completed (Graph sizeTwo sizeZ)
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {L : Low p} {μ : Multipliers L} {ε : ℝ} {N : Record.{u} μ ε}

namespace Record

/-- The wave product of the record is the one of its normal data. -/
theorem labelled_product : N.datum.geometry.labelled.toFramed = N.normalData.product := rfl

/-- Each pair `(U,TU)` with an independent entry `U` of the potential is a continuous path in the
common graph. -/
theorem EllipticBounds.potential_path {P : PotentialParameters} (H : N.EllipticBounds P)
    (θ : Ioc (0:ℝ) 1) (a : Fin 3 × Pair) :
    ∃ y : C(Icc 0 N.S, Graph θ), RealPath N.datum.geometry.labelled.toFramed
      N.datum.geometry.labelled.full (N.potentials a ∘ incl) y := by
  have h := H.potentialData.potential_class a.1 a.2.val.1 a.2.val.2
  have he : (fun z => H.potentialData.B a.1 z a.2.val.1 a.2.val.2) = N.potentials a :=
    funext (H.potential_entry a)
  have hT := H.potentialData.rate_class h
  rw [he] at h hT
  obtain ⟨y,hy⟩ := h.complex.graph_map N.length.1 hT.complex θ
  refine ⟨y,Framed.setting_smooth (B := N.datum.framed) (N.potential_labels a),
    fun t => (hy t).1,fun t => (hy t).2.trans (.of_forall fun x => ?_)⟩
  exact congrArg Complex.ofReal (N.normalData.product_T (W := N.normalData.product.full)
    (N.potential_labels a) (t,x)).symm

/-- The graph norm of the common chart on a leaf is the sum of `‖∇²u‖₂`, `‖dTu‖₂` and the weight
times `‖du‖₂` on this leaf. -/
theorem chart_cap {w : WaveChoices L} (H : WaveRecord w N) {u : ChartPoint → ℝ}
    (hu : ContDiffOn ℝ ∞ u (slab N.S)) {y : C(Icc 0 N.S, Graph (chartWeight w.η))}
    (hy : RealPath N.datum.geometry.labelled.toFramed N.datum.geometry.labelled.full
      (u ∘ incl) y) (t : Icc 0 N.S) :
    ENNReal.ofReal (H.wave.chart.cap t (y t)) =
      N.datum.framed.leafSize t 2 (N.datum.framed.hessArray u) +
        N.datum.framed.leafSize t 2 (N.datum.framed.ds (N.datum.framed.dT u)) +
        ENNReal.ofReal w.η * N.datum.framed.leafSize t 2 (N.datum.framed.ds u) := by
  have h₁ := hy.cap_size t H.wave.chart.cut
  have h₂ := (hy.spatial t).2.1
  refine (H.wave.chart.cap_eq w.weight_pos t (y t)).trans (congrArg₂ (· + ·) (h₁.trans ?_)
    (congrArg (ENNReal.ofReal w.η * ·) (h₂.symm.trans ?_)))
  · exact congrArg₂ (· + ·)
      (N.normalData.product_hessNorm (W := N.normalData.product.full) hu t)
      (N.normalData.product_gradTimeNorm (W := N.normalData.product.full) hu t)
  · exact N.normalData.product_gradNorm (W := N.normalData.product.full) hu t

/-- The sum of the graph norms of the 18 entries on a leaf. The weight is at most one. -/
theorem chart_cap_sum {w : WaveChoices L} (H : WaveRecord w N)
    {y : Fin 3 × Pair → C(Icc 0 N.S, Graph (chartWeight w.η))}
    (hy : ∀ a, RealPath N.datum.geometry.labelled.toFramed N.datum.geometry.labelled.full
      (N.potentials a ∘ incl) (y a)) (t : Icc 0 N.S) :
    ENNReal.ofReal (∑ a, H.wave.chart.cap t (y a t)) ≤
      18 * (N.datum.framed.leafSize t 2 (N.datum.framed.hessians N.potentials) +
        N.datum.framed.leafSize t 2 (N.datum.framed.d (N.datum.framed.dt N.potentials)) +
        N.datum.framed.leafSize t 2 (N.datum.framed.d N.potentials)) := by
  have hη : ENNReal.ofReal w.η ≤ 1 := ENNReal.ofReal_le_one.mpr H.wave.chart.weight_le
  have hc : Fintype.card (Fin 3 × Pair) = 18 := by decide
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => apply_nonneg _ _]
  refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun a _ => ?_).trans_eq
    (by rw [Finset.card_univ,hc,nsmul_eq_mul]; rfl)
  rw [chart_cap H (N.potential_labels a) (hy a) t]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact leafSize_mono t.2 fun z _ => partial_le (N.datum.framed.hessians N.potentials) z a
  · exact leafSize_mono t.2 fun z _ =>
      partial_le (N.datum.framed.d (N.datum.framed.dt N.potentials)) z a
  · refine (mul_le_mul' hη (leafSize_mono t.2 fun z _ =>
      partial_le (N.datum.framed.d N.potentials) z a)).trans_eq (one_mul _)

end Record

end Curvature.NormalRecord
