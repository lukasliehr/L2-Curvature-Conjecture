import Curvature.Sequence.ChartDensity
import Curvature.Sobolev.Ball
import Curvature.Sobolev.Morrey

/-!
# Scalar inequalities on the fixed coordinate ball

For `st:fd189-1:chart-sobolev` the real function is C¹ on the
larger chart ball. The continuous representative in Morrey's
inequality is therefore the original function at every point.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Sequence.CoverChart
open Harmonic (X volumeMeasure)
open Sobolev (classicalGradient)

def disk : Set X := ball 0 2

def diskMeasure : Measure X := volume.restrict disk

def diskSize (p : ℝ≥0∞) (v : X → ℝ) :=
  eLpNorm v p diskMeasure + eLpNorm (classicalGradient v) p diskMeasure

open Sobolev Morrey
open Extension.Ball.Density (Cutoff OrderedData)

def constant₂ := ENNReal.ofReal (S₃ * Ball.B 2)

def constant₆ :=
  ENNReal.ofReal (max (unitVolume 3 ^ (-1 / (6:ℝ))) (constant 3 6)) *
    ENNReal.ofReal ((Cutoff.standard 3).M₁ 2 6)

theorem constant₂_finite : constant₂ ≠ ⊤ := ENNReal.ofReal_ne_top
theorem constant₆_finite : constant₆ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem disk_mem {A : Type*} [NormedAddCommGroup A] {f : X → A}
    (hf : ContinuousOn f (ball 0 24)) (q : ℝ≥0∞) : MemLp f q diskMeasure := by
  letI : IsFiniteMeasure diskMeasure :=
    ⟨by rw [diskMeasure,Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hc : ContinuousOn f (closedBall 0 2) := hf.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine MemLp.of_bound ((hc.mono ball_subset_closedBall).aestronglyMeasurable
    measurableSet_ball) C ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using hC x (ball_subset_closedBall hx)

variable {v : X → ℝ} (hv : ContDiffOn ℝ 1 v (ball 0 24))
include hv

theorem disk_gradient : ContinuousOn (classicalGradient v) (ball 0 24) :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun _ =>
    (hv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const)

theorem disk_weak : HasWeakGradient (Ball.region (0:X) 2) v (classicalGradient v) := by
  have hh : ContDiffOn ℝ 1 v (Ball.region (0:X) 2) := hv.mono (ball_subset_ball (by norm_num))
  exact ⟨hh.continuousOn.locallyIntegrableOn measurableSet_ball,
    fun i => hasWeakDeriv_of_contDiffOn hh (axis i)⟩

theorem disk_sobolev : eLpNorm v 6 diskMeasure ≤ constant₂ * diskSize 2 v := by
  have hu := disk_mem hv.continuousOn 2
  have hd := disk_mem (disk_gradient hv) 2
  have h := (Ball.first_order (c := (0:X)) (R := 2) (by norm_num) hu hd (disk_weak hv)).1.2
  have hq : OrderedData (Ball.region (0:X) 2) 1 2 v (classicalGradient v) 0 :=
    ⟨hu,hd,MemLp.zero,fun _ => disk_weak hv,fun h => by omega⟩
  have he := Ball.Q_le_sum hq
  rw [Ball.size_sum hq] at he
  norm_num only [le_refl,if_true,show ¬(2:ℕ) ≤ 1 from by decide,if_false,add_zero] at he
  have hn := mul_pos S₃_pos (Ball.B_pos (by norm_num : (0:ℝ) < 2))
  refine h.trans ?_
  rw [ENNReal.ofReal_mul hn.le]
  refine mul_le_mul_right ((ENNReal.ofReal_le_ofReal he).trans ?_) _
  rw [ENNReal.ofReal_add (Ball.size_nonneg _ _) (Ball.size_nonneg _ _)]
  exact add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le

theorem disk_morrey (x : X) (hx : x ∈ disk) : ‖v x‖ₑ ≤ constant₆ * diskSize 6 v := by
  have hp : ((3:ℕ):ℝ) < 6 := by norm_num
  have hw := disk_weak hv
  obtain ⟨G,z,_,_,_,_,_,hb,hg,he⟩ := Morrey.on_ball hp (c := (0:X)) (R := 2)
    (by norm_num) (disk_mem hv.continuousOn _) (disk_mem (disk_gradient hv) _) hw
  have h := (hb.combined hp hg).2
  have he' := he v (hv.continuousOn.mono (ball_subset_ball (by norm_num))) EventuallyEq.rfl
  rw [he' hx,constant₆,mul_assoc]
  apply le_trans (le_iSup₂ (f := fun x (_ : x ∈ ball (0:X) 2) => ‖z x‖ₑ) x hx)
  simpa only [ENNReal.ofReal_ofNat] using! h

end Curvature.Sequence.CoverChart
