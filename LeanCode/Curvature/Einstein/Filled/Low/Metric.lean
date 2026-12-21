import Curvature.Einstein.Filled.Low.Spatial
import Curvature.Calculus.TimeIntegral

/-!
# Low metric norms on a filled slab

The metric increment is estimated in L² without assuming the
metric deviation itself belongs to L². The reciprocal weight then
allows the homogeneous L⁶ inequality on every time slice.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Filled.Low

open EndWaves.Transfer (Window Bound stateRow metricRow gradient velocity)
open Iteration (Domain size)
open Weighted (weight)
open Sobolev (classicalGradient axis S₃)

variable {T t Λ L M : ℝ} {g : X → Sym 4} (h : Window Λ L T g) (d : Base T M g)
local notation "I" => Icc (-T) T
include h d

theorem increment (ht : t ∈ I) : Bound 2 (metricRow g t - metricRow g 0) M := by
  let V := fun t x => Reduction.row 0 (stateRow g t x)
  have he (s) (hs : s ∈ I) : Bound 2 (V s) M :=
    (state_two h d hs).dominate ((Reduction.row 0).continuous.comp
      (h.state_smooth hs).continuous).aestronglyMeasurable (fun _ => Reduction.row_le _ _)
  have hΩ : MapsTo spacetime (I ×ˢ univ) h.Ω := fun z hz => h.slab _ hz.1 _
  have ha : ContinuousOn (Function.uncurry (metricRow g)) (I ×ˢ univ) :=
    ((entryEquiv 4).continuous.comp_continuousOn h.smooth.continuousOn).comp
      spacetime.continuous.continuousOn hΩ
  have hb : ContinuousOn (Function.uncurry V) (I ×ˢ univ) :=
    ((Reduction.row 0).continuous.comp_continuousOn
      (StateEquation.state_smooth h.domain h.smooth).continuousOn).comp
        spacetime.continuous.continuousOn hΩ
  have h₀ : (0:ℝ) ∈ I := ⟨neg_nonpos.mpr h.time.le,h.time.le⟩
  obtain ⟨hm,hl⟩ := Calculus.time_integral isOpen_univ ha hb
    (fun x _ s hs => h.metric_time (Ioo_subset_Icc_self hs) x)
    (p := 2) (.inl rfl) d.nonneg (fun s hs => by
      rw [Measure.restrict_univ,← toReal_eLpNorm (he s hs).mem.1]
      exact ⟨(he s hs).mem,(he s hs).le⟩) ht h₀
  rw [Measure.restrict_univ] at hm hl
  rw [← toReal_eLpNorm hm.1,sub_zero] at hl
  exact ⟨hm,hl.trans (mul_le_of_le_one_right d.nonneg ((abs_le.mpr ht).trans h.short))⟩

theorem metric_two (ht : t ∈ I) : Bound 2 (weight⁻¹ • difference g t) (2*M) := by
  let f := metricRow g t - metricRow g 0
  have h₀ : (0:ℝ) ∈ I := ⟨neg_nonpos.mpr h.time.le,h.time.le⟩
  have hc : Continuous f := (h.metric_smooth ht).continuous.sub (h.metric_smooth h₀).continuous
  have he : Bound 2 (weight⁻¹ • f) M := by
    refine (increment h d ht).dominate (((Weighted.weight_smooth.continuous.inv₀
      (fun x => (Weighted.weight_pos x).ne')).smul hc).aestronglyMeasurable) fun x => ?_
    rw [Pi.smul_apply',norm_smul,Pi.inv_apply,Real.norm_of_nonneg
      (inv_nonneg.mpr (Weighted.weight_pos x).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (Weighted.weight_ge_one x))
  rw [show difference g t = f + difference g 0 by unfold difference f; abel,
    smul_add,two_mul]
  exact he.add d.metric (by norm_num)

theorem metric_six (ht : t ∈ I) : Bound 6 (difference g t) (S₃*M) := by
  have hd : Bound 2 (classicalGradient (difference g t)) M := by
    have hs : ContDiff ℝ 1 (difference g t) :=
      ((h.metric_smooth ht).sub contDiff_const).of_le (by simp)
    refine (state_two h d ht).dominate
      (Sobolev.classicalGradient_continuous hs).aestronglyMeasurable fun x => ?_
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have he (j : Fin 3) : classicalGradient (difference g t) x j =
        Reduction.row j.succ (stateRow g t x) :=
      (DFunLike.congr_fun (fderiv_sub_const (𝕜 := ℝ) (x := x)
        (f := metricRow g t) (entryEquiv 4 eta)) (axis j)).trans (h.metric_space ht x j)
    rw [Sobolev.gradient_norm_sq,Reduction.norm_sq,Fin.sum_univ_succ]
    simp_rw [he]
    exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨hm,hb⟩ := EndWaves.Transfer.weighted_value (f := difference g t)
    (((h.metric_smooth ht).sub contDiff_const).of_le (by simp)) (metric_two h d ht).mem hd.mem
  rw [← toReal_eLpNorm hm.1,← toReal_eLpNorm hd.mem.1] at hb
  exact ⟨hm,hb.trans (mul_le_mul_of_nonneg_left hd.le Sobolev.S₃_pos.le)⟩

end Curvature.Einstein.Filled.Low
