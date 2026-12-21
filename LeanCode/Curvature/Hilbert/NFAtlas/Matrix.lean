import Curvature.Hilbert.NFAtlas.Jet
import Curvature.Harmonic.ChartBounds.Coordinates

/-!
# The inverse matrix and the connection in an open chart

Each derivative of the inverse introduces one first derivative
of the metric. The Christoffel symbols use one such derivative
before taking partials. Consequently the latter estimate uses
one fewer derivative and carries one extra factor of the scale.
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

open RicciCoordinates (Mat Metric₂ Γ)
open Harmonic (metricMatrix_two smooth_metricMatrix field_metricMatrix)

def invCost (C : ℝ) : ℕ → ℝ
  | 0 => C
  | m + 1 => C + 3 * (2^m * (3 * (2^m * invCost C m * C)) * invCost C m)

theorem invCost_nonneg {C : ℝ} (hc : 0 ≤ C) (m : ℕ) : 0 ≤ invCost C m := by
  induction m with
  | zero => exact hc
  | succ m ih => rw [invCost]; positivity

def gammaCost (C : ℝ) (m : ℕ) :=
  (1/2:ℝ) * (3 * (2^m * invCost C m * (C+C+C)))

theorem gammaCost_nonneg {C : ℝ} (hc : 0 ≤ C) (m : ℕ) : 0 ≤ gammaCost C m := by
  have := invCost_nonneg hc m
  unfold gammaCost
  positivity

structure MetricJet (p : Site) (m : ℕ) (C : ℝ) (G : X → Mat 3) : Prop where
  smooth : ContDiffOn ℝ ∞ G p.U
  metric : Metric₂ G p.U
  one : 1 ≤ C
  entries : ∀ i j, Jet p m C (fun y => G y i j)
  bound : ∀ i j, |(G p.x)⁻¹ i j| ≤ C

namespace MetricJet

variable {p : Site} {m n : ℕ} {C : ℝ} {G : X → Mat 3}

theorem lower (h : MetricJet p m C G) (hn : n ≤ m) : MetricJet p n C G :=
  ⟨h.smooth,h.metric,h.one,fun i j => (h.entries i j).lower hn,h.bound⟩

theorem inverse_smooth (h : MetricJet p m C G) :
    ContDiffOn ℝ ∞ (fun y => (G y)⁻¹) p.U := by
  apply p.isOpen.contDiffOn_iff.mpr
  intro y hy
  have hu := (G y).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (h.metric.inv y hy))
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse ℝ hu.unit).comp y (h.smooth.contDiffAt (p.isOpen.mem_nhds hy))

theorem inverse_formula (h : MetricJet p m C G) (a i j : Fin 3) :
    EqOn (part a (fun y => (G y)⁻¹ i j)) (fun y =>
      -(∑ v, (∑ u, (G y)⁻¹ i u * part a (fun z => G z u v) y) * (G y)⁻¹ v j)) p.U := by
  intro y hy
  change RicciCoordinates.part a (fun z => (G z)⁻¹ i j) y = _
  rw [RicciCoordinates.part_coord (h.metric.inverse_diff hy),h.metric.inverse_part hy]
  simp only [part,RicciCoordinates.D,Matrix.neg_apply,Matrix.mul_apply,RicciCoordinates.grad,
    ← RicciCoordinates.part_coord (h.metric.diff hy)]
  rfl

theorem inverse (h : MetricJet p m C G) (i j : Fin 3) :
    Jet p m (invCost C m) (fun y => (G y)⁻¹ i j) := by
  induction m generalizing i j with
  | zero => exact Jet.zero (RicciCoordinates.coord_regular h.inverse_smooth i j) (h.bound i j)
  | succ m ih =>
    have hl := h.lower (Nat.le_succ m)
    have hc := zero_le_one.trans h.one
    have hi := invCost_nonneg hc m
    refine Jet.succ (RicciCoordinates.coord_regular h.inverse_smooth i j)
      ((h.bound i j).trans (by rw [invCost]; exact le_add_of_nonneg_right (by positivity))) ?_
    intro a
    have hn (v : Fin 3) := Jet.sum (ι := Fin 3) fun u =>
      (ih hl i u).mul ((h.entries u v).first a)
    have he := (Jet.sum (ι := Fin 3) fun v => (hn v).mul (ih hl v j)).neg
    refine (he.congr (h.inverse_formula a i j).symm).mono ?_
    simp only [Fintype.card_fin,Nat.cast_ofNat,invCost]
    have hL := zero_le_one.trans p.one
    linarith only [mul_nonneg hc hL]

theorem gamma_formula (h : MetricJet p m C G) (k i j : Fin 3) :
    EqOn (Γ G k i j) (fun y => (1/2:ℝ) * ∑ l, (G y)⁻¹ k l *
      (part i (fun z => G z j l) y + part j (fun z => G z i l) y -
       part l (fun z => G z i j) y)) p.U := by
  intro y hy
  change _ = (1/2:ℝ) * ∑ l, (G y)⁻¹ k l *
    (RicciCoordinates.part i (fun z => G z j l) y + RicciCoordinates.part j (fun z => G z i l) y -
      RicciCoordinates.part l (fun z => G z i j) y)
  simp only [RicciCoordinates.part_coord (h.metric.diff hy)]
  rfl

theorem gamma (h : MetricJet p (m+1) C G) (k i j : Fin 3) :
    Jet p m (gammaCost C m * p.L) (Γ G k i j) := by
  have hl := h.lower (Nat.le_succ m)
  have he := (Jet.sum (ι := Fin 3) fun l => (hl.inverse k l).mul
    ((((h.entries j l).first i).add ((h.entries i l).first j)).sub ((h.entries i j).first l))).smul
      (1/2:ℝ)
  refine (he.congr (h.gamma_formula k i j).symm).mono ?_
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  simp only [Fintype.card_fin,Nat.cast_ofNat,gammaCost]
  exact le_of_eq (by ring)

end MetricJet
end NFAtlas
end Curvature.ClassicalLapse
