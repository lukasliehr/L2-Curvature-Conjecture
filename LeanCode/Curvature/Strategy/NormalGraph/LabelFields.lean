import Curvature.Strategy.Framed.Slab
import Curvature.Strategy.NormalGraph.ConnectionSpeed
import Curvature.Strategy.NormalGraph.LowNorms

/-!
# The framed product of arbitrary normal labels

For `st:fd039-1:transport-sources` and `st:fm039-2:graph-transport`. The metrics, the lapse and the
second forms of a normal product with labels in `ℝ³` are jointly smooth up to both caps, and the
metrics are a path of comparable metrics. The label maps preserve the leaf volumes, so the
connection bounds of the framed product are bounds for the arrays of the slab.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Bel (ChartPoint)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open NormalLapse.Product (G n)
open Optical (Lapse.slab)
open Optical.Lapse.Labels (framed)

local notation "A₄" => 𝓡∂ 4

universe u
variable (S : Slab.{u}) {F : ℝ × X → S.M} (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)

section Smooth

/-- The second form of the framed product is the second form in the labels. -/
theorem second_label {z : ChartPoint} (hz : z ∈ Lapse.slab S.τ) :
    (framed P S.setting).product.k z = P.second z.1 z.2 := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  refine ((framed P S.setting).product_k z u v).trans
    ((Optical.Lapse.Labels.k_push P hz u v).trans ?_)
  have h (w : X) : Optical.Lapse.Labels.push A₄ S.g S.t F z (0,w) =
      mfderiv 𝓘(ℝ,X) A₄ (NormalLapse.leaf F z.1) z.2 w := by
    rw [Optical.Lapse.Labels.push_apply,zero_smul,zero_add]
    rfl
  rw [h,h]
  exact (S.setting.leafK_apply (label_level P ⟨z.1,hz.1⟩) z.2 u v).symm

theorem second_path : ContDiffOn ℝ ∞ (coeff P.second) (Icc 0 S.τ ×ˢ univ) :=
  (framed P S.setting).second_smooth.congr fun _ hz => (second_label S P hz).symm

include P in
theorem lapse_path : ContDiffOn ℝ ∞ (fun z : ℝ × X => n A₄ S.g S.t F z.1 z.2)
    (Icc 0 S.τ ×ˢ univ) := Optical.Lapse.Framed.regular (framed P S.setting).smooth_n

include P in
/-- Comparable metrics of the labels are a metric path. -/
theorem metric_path {Q : ℝ} (hc : ∀ s : S.J, Comparable (G A₄ S.g F s) Q) :
    MetricPath S.τ Q (G A₄ S.g F) where
  smooth := Optical.Lapse.Framed.regular (framed P S.setting).smooth_g
  metric _ ht := P.slice_metric ht
  comparable t ht := hc ⟨t,ht⟩

end Smooth

section Norms

/-- The leaf norms of the framed product of arbitrary normal labels. -/
theorem framed_slice (q : ℝ≥0∞) (f : S.M → ℝ) (u : S.J) :
    eLpNorm (fun x => f (F (u,x))) q ((framed P S.setting).leaf u) = S.slice q f u := by
  rw [(framed P S.setting).leaf_volume u.property]
  exact label_slice S P q f u

variable {ι : Type*} [Fintype ι]

/-- The mixed norms of the framed product are the ones of the slab. -/
theorem framed_mixed {U : ι → S.M → ℝ} {V : ι → ChartPoint → ℝ}
    (h : ∀ a, ∀ z ∈ Lapse.slab S.τ, V a z = U a (F z)) (p q : ℝ≥0∞) :
    (framed P S.setting).mixed p q V = S.mixed (Ioo 0 S.τ) p q (S.len U) := by
  rw [S.mixed_open]
  refine eLpNorm_congr_ae ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun u hu => ?_))
  refine Eq.trans ?_ (framed_slice S P q (S.len U) ⟨u,hu⟩)
  refine congrArg (fun f => eLpNorm f q ((framed P S.setting).leaf u)) (funext fun x => ?_)
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => by rw [h a (u,x) ⟨hu,mem_univ _⟩])

/-- The connection bounds in arbitrary normal labels are bounds for the arrays of the slab. -/
theorem connection_bounds_iff {m : ℝ} : (framed P S.setting).ConnectionBounds m ↔ 0 ≤ m ∧
    S.mixed (Ioo 0 S.τ) ⊤ 2 (S.len S.A) + S.mixed (Ioo 0 S.τ) ⊤ 2 (S.len (S.full S.A)) ≤
      ENNReal.ofReal m ∧
    S.mixed (Ioo 0 S.τ) ⊤ 4 (S.len S.A₀) + S.mixed (Ioo 0 S.τ) ⊤ 2 (S.len (S.grad S.A₀)) ≤
      ENNReal.ofReal m := by
  have hA (μ α β : Fin 4) : ∀ z ∈ Lapse.slab S.τ,
      (framed P S.setting).conn μ α β z = S.conn μ α β (F z) :=
    fun _ hz => Optical.Lapse.Labels.conn_push hz μ α β
  have h₁ : (framed P S.setting).mixed ⊤ 2 (framed P S.setting).pairs =
      S.mixed (Ioo 0 S.τ) ⊤ 2 (S.len S.A) := framed_mixed S P (fun _ => hA _ _ _) _ _
  have h₂ : (framed P S.setting).mixed ⊤ 2 ((framed P S.setting).full (framed P S.setting).pairs) =
      S.mixed (Ioo 0 S.τ) ⊤ 2 (S.len (S.full S.A)) := framed_mixed S P
    (fun a _ hz => Optical.Lapse.Labels.D_push (S.A_smooth a.2) (hA _ _ _) hz a.1) _ _
  have h₃ : (framed P S.setting).mixed ⊤ 4 (framed P S.setting).pairs₀ =
      S.mixed (Ioo 0 S.τ) ⊤ 4 (S.len S.A₀) := framed_mixed S P (fun _ => hA _ _ _) _ _
  have h₄ : (framed P S.setting).mixed ⊤ 2 ((framed P S.setting).d (framed P S.setting).pairs₀) =
      S.mixed (Ioo 0 S.τ) ⊤ 2 (S.len (S.grad S.A₀)) := framed_mixed S P
    (fun a _ hz => Optical.Lapse.Labels.D_push (S.A₀_smooth a.2) (hA _ _ _) hz a.1.succ) _ _
  rw [← h₁,← h₂,← h₃,← h₄]
  exact ⟨fun h => ⟨h.nonneg,h.spatial,h.temporal⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

end Norms

end Curvature.Strategy.NormalGraph
