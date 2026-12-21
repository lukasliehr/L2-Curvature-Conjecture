import Curvature.Graph.Ambient.Energy
import Curvature.Measure.BallVolume

/-!
# Integrating the local mass over all centres

The kernel is Borel on the full product of centre and spacetime.
The opposite section of the moving ball is an ordinary ball of
the same radius. Its volume is independent of the spacetime point.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap
noncomputable section

namespace Curvature.Graph.Ambient
open Weighted (X)
open Sobolev (Domain axis directional MultiIndex coordinateDirections Hs)
open Einstein (point spacetime)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Weighted (weight weight_pos weight_ge_one)

local notation "F" => Einstein.X

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : F → V} {Y : ℝ × X → X} {D : Set X} {a T β S : ℝ} {j n : ℕ} {N : ℕ → ℝ}

def kernel (a : ℝ) (n : ℕ) (Q : F → V) :=
  {u : X × F | dist u.1 (spacetime.symm u.2).2 < 2}.indicator
    (fun u => energy a n Q u.2)

def mass (a : ℝ) (n : ℕ) (Q : F → V) (x : X) := ∫⁻ z, kernel a n Q (x,z)

theorem kernel_measurable (n : ℕ) (ha : 0 < a) (hQ : ContDiffOn ℝ ∞ Q (openSlab a)) :
    Measurable (kernel a n Q) :=
  ((energy_measurable n ha hQ).comp measurable_snd).indicator
    (isOpen_lt (continuous_fst.dist (spacetime.symm.continuous.comp continuous_snd).snd)
      continuous_const).measurableSet

theorem mass_measurable (n : ℕ) (ha : 0 < a) (hQ : ContDiffOn ℝ ∞ Q (openSlab a)) :
    Measurable (mass a n Q) := (kernel_measurable n ha hQ).lintegral_prod_right'

theorem kernel_eq (n : ℕ) (Q : F → V) {x : X} {z : F} (hz : z ∈ cylinder a x) :
    kernel a n Q (x,z) = ENNReal.ofReal (raw n Q z) := by
  have hx : dist x (spacetime.symm z).2 < 2 := (dist_comm _ _).trans_lt hz.2
  rw [kernel,indicator_of_mem
    (show (x,z) ∈ {u : X × F | dist u.1 (spacetime.symm u.2).2 < 2} from hx),
    energy,indicator_of_mem (show z ∈ slab a from hz.1)]

theorem mass_le (a : ℝ) (n : ℕ) (Q : F → V) (x : X) :
    mass a n Q x ≤ ∫⁻ z, energy a n Q z :=
  lintegral_mono fun z => by
    unfold kernel indicator
    split_ifs with h
    · exact le_rfl
    · exact zero_le

theorem mass_integral (n : ℕ) (ha : 0 < a) (hQ : ContDiffOn ℝ ∞ Q (openSlab a)) :
    (∫⁻ x, mass a n Q x) =
      volume (ball (0:X) 2) * ∫⁻ z, energy a n Q z := by
  unfold mass
  rw [lintegral_lintegral_swap (f := fun x z => kernel a n Q (x,z))
    (kernel_measurable n ha hQ).aemeasurable,
    ← lintegral_const_mul _ (energy_measurable n ha hQ)]
  apply lintegral_congr
  intro z
  have he : (fun x => kernel a n Q (x,z)) =
      (ball (spacetime.symm z).2 2).indicator (fun _ => energy a n Q z) := by
    funext x
    simp only [kernel,indicator,mem_setOf_eq,Metric.mem_ball]
  rw [he,lintegral_indicator measurableSet_ball,setLIntegral_const,
    (ball_volume_two_three (Or.inr rfl) _ _).1,
    (ball_volume_two_three (Or.inr rfl) (0:X) _).1,mul_comm]

/-- Comparison of a local L² norm against a pointwise square-root
bound. Off the moving cylinder the field is identically zero. -/
theorem local_square {f : F → V} {x : X} {B : ℝ} (hb : 0 ≤ B)
    (hs : ∀ z ∉ cylinder a x, f z = 0)
    (h : ∀ z ∈ cylinder a x, ‖f z‖ ≤ B * Real.sqrt (raw n Q z)) :
    eLpNorm f 2 volume ^ 2 ≤ ENNReal.ofReal B ^ 2 * mass a n Q x := by
  rw [square_integral,mass,← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro z
  dsimp only
  by_cases hz : z ∈ cylinder a x
  · rw [kernel_eq n Q hz,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow hb,← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (h z hz) 2).trans_eq ?_)
    rw [mul_pow,Real.sq_sqrt (raw_nonneg n Q z)]
  · simp [hs z hz]

theorem local_norm {f : F → V} {x : X} {B : ℝ} (hb : 0 ≤ B)
    (hs : ∀ z ∉ cylinder a x, f z = 0)
    (h : ∀ z ∈ cylinder a x, ‖f z‖ ≤ B * Real.sqrt (raw n Q z))
    (hfin : mass a n Q x < ⊤) :
    (eLpNorm f 2 volume).toReal ≤ B * Real.sqrt (mass a n Q x).toReal := by
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hfin.ne) (local_square hb hs h)
  rw [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hb] at ht
  apply le_of_sq_le_sq _ (by positivity)
  rwa [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]

end Curvature.Graph.Ambient
