import Curvature.Hilbert.NFAtlas.Initial
import Curvature.Hilbert.NFAtlas.Top
import Curvature.Hilbert.NFAtlas.Growth

/-!
# Propagating the pointwise metric bounds

For Lemma 6.36 a fixed chart point suffices for Grönwall at every
successive order. The estimate uses no a priori integrability of
the positive-order derivatives at later times.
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

def startCost (W : ℝ) := baseCost W + arrayConstant * W

def metricCost (q : ℕ) (W B : ℝ) : ℕ → ℝ
  | 0 => baseCost W
  | m+1 => max (baseCost W) ((1 + Fintype.card (Slot (m+1)) * startCost W) *
      Real.exp (Fintype.card (Slot (m+1)) * growth q m (metricCost q W B m) B * W))

theorem metricCost_ge (q : ℕ) (W B : ℝ) (m : ℕ) :
    baseCost W ≤ metricCost q W B m := by
  cases m with
  | zero => exact le_rfl
  | succ m => rw [metricCost]; exact le_max_left _ _

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {d : ℝ} (F : Family A 0 d 0)
    (t : ℝ) (ht : t ∈ Icc 0 d) (i : Fin (N+1))
    {m q : ℕ} {B W : ℝ} {x : X}

theorem pointwise (h : F.Limited q W) (hB : 1 ≤ B) (hi : Inputs F q B)
    (hm : m ≤ q+1) : Through F m (metricCost q W B m) := by
  induction m with
  | zero =>
    intro t ht i x hx α hα a b
    rw [Weighted.degree_eq_zero.mp (Nat.eq_zero_of_le_zero hα),partial_zero]
    exact (matrix_bounds F t ht i h (A.subset i hx) a b).1
  | succ m ih =>
    have hl := ih (by omega)
    have hc := metricCost_ge q W B m
    have hc₀ := zero_le_one.trans (base_one W)
    have hw := zero_le_one.trans h.one
    have hs : 0 ≤ startCost W :=
      add_nonneg hc₀ (mul_nonneg (zero_le_one.trans one_le_arrayConstant) hw)
    have hg := growth_nonneg q m (hc₀.trans hc) (zero_le_one.trans hB)
    intro t ht i x hx α hα a b
    let u (z : Slot (m+1)) (s : ℝ) :=
      classicalPartial z.1.val (metricEntry F i z.2.1 z.2.2 s) x
    let v (z : Slot (m+1)) (s : ℝ) :=
      classicalPartial z.1.val (source F i z.2.1 z.2.2 s) x
    have he := finite_growth F.lt.le h.time hs hg u v (total F i (m+1) x)
      (fun _ => rfl) (total_continuous F i (m+1) hx)
      (fun z => initial_point F i z.2.1 z.2.2 h
        ((Weighted.mem_indices.mp z.1.property).trans hm) hx)
      (fun z s hu => (increment F i z.2.1 z.2.2 hu z.1.val (A.subset i hx)).1)
      (fun z s hu => source_root F s hu i h hB hi hc hl (Nat.le_of_succ_le_succ hm)
        hx (Weighted.mem_indices.mp z.1.property) z.2.1 z.2.2) t ht
    rw [metricCost]
    exact (le_total F i hα a b x t).trans (he.trans (le_max_right _ _))

end NFAtlas
end Curvature.ClassicalLapse
