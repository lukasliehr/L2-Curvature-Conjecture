import Curvature.Registration.Family.Geometry.Constants
import Curvature.ScalarRegion.MetricNorm
import Curvature.Sobolev.Ball

/-!
# Sobolev estimate for a comparable metric on the graph ball

For st:fd187-1:metric-norm and jet:trace use the H¹ sum with one
Hilbert–Schmidt differential. The Fourier ball estimate has constant
independent of the target dimension. The comparison costs Λ^{5/4}
for H¹ and Λ^{1/4} for the return to graph L⁶.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Registration.GraphSobolev
open Harmonic (X)
open Sobolev (classicalGradient S₃)
open Curvature.ScalarRegion

variable (F : FamilyConstants)

def constant : ℝ := F.Λ ^ (1/4:ℝ) * ((S₃ * Sobolev.Ball.B F.RU) * F.Λ ^ (5/4:ℝ))

theorem constant_pos : 0 < constant F :=
  mul_pos (Real.rpow_pos_of_pos F.Λ_pos _)
    (mul_pos (mul_pos Sobolev.S₃_pos (Sobolev.Ball.B_pos (F.R₁_pos.trans F.middle)))
      (Real.rpow_pos_of_pos F.Λ_pos _))

variable {F} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : X → E} {G : X → Chart.Form X}

theorem mem {Y : Type*} [NormedAddCommGroup Y] {w : X → Y}
    (hw : ContinuousOn w (ball 0 F.RV)) (p : ℝ≥0∞) :
    MemLp w p (volume.restrict (ball 0 F.RU)) := by
  letI : IsFiniteMeasure (volume.restrict (ball (0:X) F.RU)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hc := hw.mono (closedBall_subset_ball F.outer)
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine MemLp.of_bound ((hc.mono ball_subset_closedBall).aestronglyMeasurable
    measurableSet_ball) C ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using hC x (ball_subset_closedBall hx)

theorem euclidean (v : X → E) (D : Set X) :
    MetricNorm.euclideanSize D v (fderiv ℝ v) =
      eLpNorm v 2 (volume.restrict D) + eLpNorm (classicalGradient v) 2 (volume.restrict D) := by
  unfold MetricNorm.euclideanSize
  congr 1
  rw [← eLpNorm_norm (classicalGradient v)]
  apply eLpNorm_congr_ae
  refine .of_forall fun x => ?_
  change MetricNorm.euclideanLength (fderiv ℝ v x) = ‖classicalGradient v x‖
  rw [← Real.sqrt_sq (norm_nonneg (classicalGradient v x)),Sobolev.gradient_norm_sq]
  rfl

theorem euclidean_bound [FiniteDimensional ℝ E] (hv : ContDiffOn ℝ 1 v (ball 0 F.RV)) :
    MetricNorm.euclideanSize (ball 0 F.RU) v (fderiv ℝ v) < ⊤ ∧
    eLpNorm v 6 (volume.restrict (ball 0 F.RU)) ≤
      ENNReal.ofReal (S₃ * Sobolev.Ball.B F.RU) *
        MetricNorm.euclideanSize (ball 0 F.RU) v (fderiv ℝ v) := by
  let D := Sobolev.Ball.region (0:X) F.RU
  have hs : ContDiffOn ℝ 1 v D := hv.mono (ball_subset_ball F.outer.le)
  have hc : ContinuousOn (classicalGradient v) (ball 0 F.RV) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun _ =>
      (hv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const)
  have hw : Sobolev.HasWeakGradient D v (classicalGradient v) :=
    ⟨hs.continuousOn.locallyIntegrableOn measurableSet_ball,
      fun i => Sobolev.hasWeakDeriv_of_contDiffOn hs (Sobolev.axis i)⟩
  have hu := mem (F := F) hv.continuousOn 2
  have hd := mem (F := F) hc 2
  have hr := F.R₁_pos.trans F.middle
  have H := (Sobolev.Ball.first_order (c := (0:X)) hr hu hd hw).1.2
  have hq : Extension.Ball.Density.OrderedData D 1 2 v (classicalGradient v) 0 :=
    ⟨hu,hd,MemLp.zero,fun _ => hw,fun h => by omega⟩
  have he := Sobolev.Ball.Q_le_sum hq
  rw [Sobolev.Ball.size_sum hq] at he
  norm_num only [le_refl,if_true,show ¬(2:ℕ) ≤ 1 from by decide,if_false,add_zero] at he
  rw [euclidean]
  refine ⟨ENNReal.add_lt_top.mpr ⟨hu.2,hd.2⟩,H.trans ?_⟩
  rw [ENNReal.ofReal_mul (mul_pos Sobolev.S₃_pos (Sobolev.Ball.B_pos hr)).le]
  refine mul_le_mul_right ((ENNReal.ofReal_le_ofReal he).trans ?_) _
  rw [ENNReal.ofReal_add (Sobolev.Ball.size_nonneg _ _) (Sobolev.Ball.size_nonneg _ _)]
  exact add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le

variable (hs : ∀ x ∈ ball (0:X) F.RU, ∀ v w, G x v w = G x w v)
    (hc : ∀ x ∈ ball (0:X) F.RU, SpatialCap.Comparable F.Λ (G x))

include hs hc

theorem volume_bound :
    (MetricNorm.measure G).restrict (ball 0 F.RU) ≤
      ENNReal.ofReal (F.Λ ^ (3/2:ℝ)) • volume.restrict (ball 0 F.RU) := by
  rw [MetricNorm.measure,restrict_withDensity measurableSet_ball,← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact ENNReal.ofReal_le_ofReal (SpatialCap.density_bound F.one_le (hs x hx) (hc x hx)).1.2

theorem metric_bound [FiniteDimensional ℝ E] (hG : ContinuousOn G (ball 0 F.RU))
    (hv : ContDiffOn ℝ 1 v (ball 0 F.RV)) :
    MetricNorm.size G (ball 0 F.RU) v (fderiv ℝ v) < ⊤ ∧
    eLpNorm v 6 ((MetricNorm.measure G).restrict (ball 0 F.RU)) ≤
      ENNReal.ofReal (constant F) * MetricNorm.size G (ball 0 F.RU) v (fderiv ℝ v) := by
  have hΛ := F.Λ_pos
  have hS := Sobolev.S₃_pos
  have hB := Sobolev.Ball.B_pos (F.R₁_pos.trans F.middle)
  have hm := MetricNorm.comparison F.one_le measurableSet_ball
    ((ae_restrict_mem measurableSet_ball).mono hs)
    ((ae_restrict_mem measurableSet_ball).mono hc)
    (hG.aestronglyMeasurable measurableSet_ball) v (fderiv ℝ v)
  obtain ⟨h₁,h₂⟩ := euclidean_bound (F := F) hv
  refine ⟨hm.1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₁),?_⟩
  refine (eLpNorm_mono_measure _ (volume_bound (F := F) hs hc)).trans
    ((eLpNorm_smul_measure_le _ _ _ _).trans ?_)
  have he : ENNReal.ofReal (F.Λ ^ (3/2:ℝ)) ^ (1 / (6:ℝ≥0∞)).toReal =
      ENNReal.ofReal (F.Λ ^ (1/4:ℝ)) := by
    rw [ENNReal.toReal_div,ENNReal.toReal_ofNat,ENNReal.toReal_one,
      ENNReal.ofReal_rpow_of_pos (by positivity),← Real.rpow_mul hΛ.le]
    norm_num
  rw [smul_eq_mul,he,constant,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    mul_assoc,mul_assoc]
  exact mul_le_mul_right (h₂.trans (mul_le_mul_right hm.2 _)) _

end Curvature.Registration.GraphSobolev
