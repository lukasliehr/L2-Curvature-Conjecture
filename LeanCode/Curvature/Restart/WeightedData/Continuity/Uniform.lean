import Curvature.Restart.WeightedData.Continuity.Classes
import Curvature.Restart.WeightedData.Continuity.Exhaust
import Curvature.Restart.WeightedData.Continuity.Window

/-!
# Uniform bound, exhaustion and continuity

The initial cost is computed on the original exterior. The same
time bound applies to each inner and outer radius and to both time
intervals. The full exterior norm is used only after exhaustion.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior.Continuity

open Weighted (MemWeighted)

def initialCost (Λ u v : ℝ) : ℝ := Λ ^ 3 * (2 * (u ^ 2 + v ^ 2))
def energyCost (a Λ C u v : ℝ) : ℝ := Real.exp (C*a) * (1 + initialCost Λ u v)
def pathCost (a Λ C u v : ℝ) : ℝ := 4 * Real.sqrt (Λ ^ 3 * energyCost a Λ C u v)

def metricSize (R : ℝ) (g : X → Mat) := (weightedNorm (exterior R) 2 (-1/2) (deviation g)).toReal
def secondSize (R : ℝ) (k : X → Mat) := (weightedNorm (exterior R) 1 (-3/2) k).toReal

def EnergyRate (R C b : ℝ) (g k : ℝ → X → Mat) : Prop :=
  ∀ m : X → ℝ, Multiplier R gradientCost m → (∀ x ∈ exterior R, m x ≤ weight x) →
  ∀ t ∈ Ico 0 b, ∃ d : ℝ, HasDerivWithinAt (fun s => energy R (g s) (k s) m) d (Ici 0) t ∧
    |d| ≤ C * (1 + energy R (g t) (k t) m)

variable {J : Set ℝ} {a b Λ R C L P : ℝ} {g k : ℝ → X → Mat}

namespace Window

variable (h : Window J R Λ b g k)
include h

theorem integrable (hL : R+1 ≤ L) (hP : 2*L < P) (t : ℝ) (ht : t ∈ J) :
    Integrable (density (g t) (k t) (multiplier L P)) (vol (exterior R)) :=
  integrable_density (slice_smooth h.hg ht) (slice_smooth h.hk ht)
    (h.metric t ht).positive (admissible h.radius hL hP)

theorem initial (hg : MemWeighted (exterior R) 2 (-1/2) (deviation (g 0)))
    (hk : MemWeighted (exterior R) 1 (-3/2) (k 0))
    (hL : R+1 ≤ L) (hP : 2*L < P) :
    energy R (g 0) (k 0) (multiplier L P) ≤
      initialCost Λ (metricSize R (g 0)) (secondSize R (k 0)) := by
  have hp := zero_lt_one.trans_le (h.metric 0 h.zero).lower
  have hu := slice_smooth h.hg h.zero
  have hv := slice_smooth h.hk h.zero
  have hq := (square_bounds (deviation_smooth hu) hv).2
  have heq : Continuity.outer R (square (deviation (g 0)) (k 0)) = Continuity.outer R (Wsq (g 0) (k 0)) :=
    outer_square_eq hu hv
  rw [heq] at hq
  have he := energy_le (h.metric 0 h.zero) h.radius hL (h.integrable hL hP 0 h.zero)
  have hn : 0 ≤ initialCost Λ (metricSize R (g 0)) (secondSize R (k 0)) := by
    unfold initialCost
    positivity
  apply (ENNReal.ofReal_le_ofReal_iff hn).mp
  refine he.trans (mul_le_mul_right ((outer_mono (by linarith : R ≤ L) _).trans hq) _ |>.trans_eq ?_)
  rw [initialCost,metricSize,secondSize,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hg.2.ne,ENNReal.ofReal_toReal hk.2.ne]

theorem compact (ha : b ≤ a) (hc : 0 ≤ C) (hd : EnergyRate R C b g k)
    (hg : MemWeighted (exterior R) 2 (-1/2) (deviation (g 0)))
    (hk : MemWeighted (exterior R) 1 (-3/2) (k 0))
    (hL : R+1 ≤ L) (hP : 2*L < P) :
    let E := fun t => energy R (g t) (k t) (multiplier L P)
    let N := energyCost a Λ C (metricSize R (g 0)) (secondSize R (k 0))
    (∀ t ∈ J, 1 + E t ≤ N) ∧ ∀ s ∈ J, ∀ t ∈ J, |E t - E s| ≤ C * N * |t-s| := by
  have hm := admissible h.radius hL hP
  refine h.growth_on ha hc (h.continuous hm) ?_
    (hd _ hm (fun x _ => multiplier_le _ _ x)) (h.initial hg hk hL hP)
  intro t ht
  exact integral_nonneg_of_ae ((ae_restrict_mem (exterior R).isOpen.measurableSet).mono
    fun _ hx => density_nonneg (h.metric t (h.inner ht)) (k t) (multiplier L P) hx)

theorem path (ha : b ≤ a) (hc : 0 ≤ C) (hd : EnergyRate R C b g k)
    (hg : MemWeighted (exterior R) 2 (-1/2) (deviation (g 0)))
    (hk : MemWeighted (exterior R) 1 (-3/2) (k 0)) :
    Path J (2*(R+1)) g k (pathCost a Λ C (metricSize R (g 0)) (secondSize R (k 0))) := by
  let N := energyCost a Λ C (metricSize R (g 0)) (secondSize R (k 0))
  have hl := zero_lt_one.trans_le (h.metric 0 h.zero).lower
  have hN : 0 ≤ N := by unfold N energyCost initialCost; positivity
  have hr := h.radius
  refine classes h.hg h.hk (by linarith : R < 2*(R+1))
    (A := ENNReal.ofReal (Λ ^ 6)) (B := ENNReal.ofReal (Λ ^ 3) * ENNReal.ofReal (C * N))
    ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (by positivity : 0 ≤ Λ ^ 3 * N) ?_ ?_
  · intro t ht
    rw [ENNReal.ofReal_mul (by positivity)]
    refine outer_bound (h.metric t ht) hr le_rfl fun P hP =>
      ⟨h.integrable le_rfl hP t ht,?_⟩
    exact (le_add_of_nonneg_left zero_le_one).trans ((h.compact ha hc hd hg hk le_rfl hP).1 t ht)
  · intro s hs L hL t ht
    have hu : R+1 ≤ L := by linarith
    refine outer_change (h.metric t ht) (h.metric s hs) hr hu s t fun P hP =>
      ⟨h.integrable hu hP t ht,h.integrable hu hP s hs,?_⟩
    exact (le_abs_self _).trans ((h.compact ha hc hd hg hk hu hP).2 s hs t ht)

end Window
end Curvature.Restart.Exterior.Continuity
