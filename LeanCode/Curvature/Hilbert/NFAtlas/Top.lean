import Curvature.Hilbert.NFAtlas.Fields
import Curvature.Hilbert.NFAtlas.Scale

/-!
# Linear dependence on the top metric derivatives

The sum of absolute values over all entries and multi-indices
through order m+1 is continuous in time at the chosen point.
The weighted derivative calculus gives a linear estimate for
every corresponding partial of the source.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

namespace NFAtlas
open Mixed (derivs unitIndex subindices binomial)
open Weighted (degree)
open Sobolev (axis)

abbrev Slot (m : ℕ) := JetIndex m × Fin 3 × Fin 3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {d : ℝ} (F : Family A 0 d 0)
    (t : ℝ) (ht : t ∈ Icc 0 d) (i : Fin (N+1))
    {m q : ℕ} {B W : ℝ} {x : X} {C : ℝ}

def total (m : ℕ) (x : X) (t : ℝ) :=
  ∑ z : Slot m, |classicalPartial z.1.val (metricEntry F i z.2.1 z.2.2 t) x|

theorem total_nonneg (m : ℕ) (x : X) (t : ℝ) :
    0 ≤ total F i m x t :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem le_total {α : Index} (hα : degree α ≤ m) (a b : Fin 3) (x : X) (t : ℝ) :
    |classicalPartial α (metricEntry F i a b t) x| ≤ total F i m x t :=
  Finset.single_le_sum (f := fun z : Slot m =>
    |classicalPartial z.1.val (metricEntry F i z.2.1 z.2.2 t) x|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨α,Weighted.mem_indices.mpr hα⟩,a,b))

theorem total_continuous (m : ℕ) (hx : x ∈ Ω i) :
    ContinuousOn (total F i m x) (Icc 0 d) := by
  have hh (z : Slot m) :
      ContinuousOn (fun t => classicalPartial z.1.val (metricEntry F i z.2.1 z.2.2 t) x)
        (Icc 0 d) :=
    (Increments.of_smooth (A.chart i).open_target
      (fun s hs => metric_smooth F s hs i z.2.1 z.2.2)
      (metric_regular F i z.2.1 z.2.2)).slice z.1.val (A.subset i hx)
  unfold total
  exact continuousOn_finsetSum _ fun z _ => (hh z).abs

def Through (m : ℕ) (C : ℝ) : Prop :=
  ∀ t ∈ Icc 0 d, ∀ i, ∀ x ∈ Ω i, ∀ α : Index, degree α ≤ m → ∀ a b,
    |classicalPartial α (metricEntry F i a b t) x| ≤ C

def rooted (m : ℕ) (t : ℝ) (hx : x ∈ Ω i) : Site where
  U := (A.chart i).target
  x := x
  L := root m (total F i (m+1) x t)
  isOpen := (A.chart i).open_target
  mem := A.subset i hx
  one := root_one m (total_nonneg _ _ _ _ _)

include ht in
theorem metric_root (h : F.Limited q W) (hC : baseCost W ≤ C) (hl : Through F m C)
    (hx : x ∈ Ω i) :
    MetricJet (rooted F i m t hx) (m+1) C (metricMatrix (A.chart i) (F.g t)) := by
  have hc := (base_one W).trans hC
  refine ⟨Harmonic.smooth_metricMatrix (F.metric t ht) (A.atlas i),
    Harmonic.metricMatrix_two (F.metric t ht) (A.atlas i),hc,fun a b =>
      ⟨metric_smooth F t ht i a b,?_⟩,fun a b =>
        (matrix_bounds F t ht i h (A.subset i hx) a b).2.trans hC⟩
  intro α hα
  have hn := total_nonneg F i (m+1) x t
  change |classicalPartial α (metricEntry F i a b t) x| ≤
    C * root m (total F i (m+1) x t) ^ degree α
  by_cases hd : degree α ≤ m
  · exact (hl t ht i x hx α hd a b).trans (le_mul_of_one_le_right
      (zero_le_one.trans hc) (one_le_pow₀ (root_one m hn)))
  rw [show degree α = m+1 by omega,root_power _ hn]
  exact (le_total F i hα a b x t).trans
    ((le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left (by positivity) hc))

def growth (q m : ℕ) (C B : ℝ) :=
  sourceCost C B (m+1) * (↑(q+2:ℕ) * B)

theorem growth_nonneg (q m : ℕ) (hc : 0 ≤ C) (hb : 0 ≤ B) :
    0 ≤ growth q m C B :=
  mul_nonneg (sourceCost_nonneg hc hb _) (by positivity)

include ht in
theorem source_root (h : F.Limited q W) (hB : 1 ≤ B) (hi : Inputs F q B)
    (hC : baseCost W ≤ C) (hl : Through F m C) (hm : m ≤ q)
    (hx : x ∈ Ω i) {α : Index} (hα : degree α ≤ m+1) (a b : Fin 3) :
    |classicalPartial α (source F i a b t) x| ≤
      growth q m C B * (1 + total F i (m+1) x t) := by
  have hj := metric_root F t ht i h hC hl hx
  have hc := sourceCost_nonneg (zero_le_one.trans hj.one) (zero_le_one.trans hB) (m+1)
  have he := (source_jet F t ht i a b (p := rooted F i m t hx) rfl hx hj (Nat.succ_le_succ hm) hB hi).bound α hα
  have hu := ((kWeight_bounded F t ht i hi hB).1 x hx)
  rw [Real.norm_of_nonneg (kWeight_nonneg F t ht i q x)] at hu
  exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left hu hc)
    (root_le hα (total_nonneg F i _ x t)) (pow_nonneg (zero_le_one.trans (root_one _
      (total_nonneg _ _ _ _ _))) _) (mul_nonneg hc (mul_nonneg (Nat.cast_nonneg _)
        (zero_le_one.trans hB))))

end NFAtlas
end Curvature.ClassicalLapse
