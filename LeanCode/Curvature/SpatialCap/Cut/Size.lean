import Curvature.SpatialCap.Cut.Band
import Curvature.ScalarRegion.MetricNorm.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Size on the three portions of a filling

Use the frame sum on the closed cut, the full parameter ball of
the earlier graph on the graph part, and a vanishing Euclidean
error on the shrinking transition region.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSmooth)
open Harmonic (X)

variable {p : Parameters} {C : Cylinder p}

open ScalarRegion.MetricNorm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace FillSize

theorem union_lp {V : Type*} [NormedAddCommGroup V] (f : X → V) (μ : Measure X) (A B : Set X) :
    eLpNorm f 2 (μ.restrict (A ∪ B)) ≤
      eLpNorm f 2 (μ.restrict A) + eLpNorm f 2 (μ.restrict B) := by
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ⊤),ENNReal.toReal_ofNat]
  exact (ENNReal.rpow_le_rpow (lintegral_union_le _ A B) (by norm_num : (0:ℝ) ≤ 1 / 2)).trans
    (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))

variable (G : X → Chart.Form X) {A B : Set X}

theorem union (f : X → E) (F : X → X →L[ℝ] E) (A B : Set X) :
    size G (A ∪ B) f F ≤ size G A f F + size G B f F := by
  unfold size
  exact (add_le_add (union_lp _ _ _ _) (union_lp _ _ _ _)).trans_eq (add_add_add_comm _ _ _ _)

theorem mono (f : X → E) (F : X → X →L[ℝ] E) (hs : A ⊆ B) :
    size G A f F ≤ size G B f F :=
  add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl))
    (eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl))

theorem congr {f g : X → E} (hA : MeasurableSet A) (he : ∀ x ∈ A, f =ᶠ[𝓝 x] g) :
    size G A f (fderiv ℝ f) = size G A g (fderiv ℝ g) := by
  refine congrArg₂ (· + ·) (eLpNorm_congr_ae ?_) (eLpNorm_congr_ae ?_)
  · exact (ae_restrict_mem hA).mono fun _ hx => (he _ hx).eq_of_nhds
  · exact (ae_restrict_mem hA).mono fun x hx => congrArg (length (G x)) (he _ hx).fderiv_eq

theorem euclidean_bound {K : ℝ} {f : X → E} (hA : MeasurableSet A)
    (hb : ∀ x ∈ A, ‖f x‖ ≤ K ∧ ‖fderiv ℝ f x‖ ≤ K) :
    euclideanSize A f (fderiv ℝ f) ≤
      volume A ^ (1 / 2 : ℝ) * (ENNReal.ofReal K + ENNReal.ofReal (3*K)) := by
  have he (x) (hx : x ∈ A) : ‖euclideanLength (fderiv ℝ f x)‖ ≤ 3*K := by
    rw [euclideanLength,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    let D := fderiv ℝ f x
    have hu (i : Fin 3) : ‖D (Sobolev.axis i)‖ ≤ K := by
      simpa only [Sobolev.norm_axis,mul_one] using
        (D.le_opNorm (Sobolev.axis i)).trans
          (mul_le_mul_of_nonneg_right (hb x hx).2 (norm_nonneg _))
    apply le_trans (b := ∑ i : Fin 3, ‖D (Sobolev.axis i)‖)
    · exact Real.sqrt_le_iff.mpr ⟨by positivity,Finset.sum_sq_le_sq_sum_of_nonneg
        fun _ _ => norm_nonneg _⟩
    · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)
  have hh := add_le_add (eLpNorm_le_of_ae_bound (p := 2) (μ := volume.restrict A)
    ((ae_restrict_mem hA).mono (fun x hx => (hb x hx).1)))
    (eLpNorm_le_of_ae_bound (p := 2) (μ := volume.restrict A)
      ((ae_restrict_mem hA).mono he))
  simpa only [euclideanSize,Measure.restrict_apply_univ,ENNReal.toReal_ofNat,one_div,mul_add] using hh

end FillSize

namespace Region

variable (R : Region C) {s : ℝ}

def sliceForm (C : Cylinder p) (s : ℝ) (x : X) := C.slice (s,x)

theorem form_smooth (C : Cylinder p) (hs : s ∈ times) :
    ContDiff ℝ ∞ (sliceForm C s) := by
  rw [← contDiffOn_univ]
  have hg := C.smoothg.smoothOn.comp
    (show ContDiffOn ℝ ∞ (fun x : X => (s,x)) univ from contDiffOn_const.prodMk contDiffOn_id)
    (fun _ _ => ⟨hs,trivial⟩)
  exact contDiffOn_clm_apply.mpr fun _ => contDiffOn_clm_apply.mpr fun _ =>
    (hg.clm_apply contDiffOn_const).clm_apply contDiffOn_const

theorem graph_form_smooth : ContDiffOn ℝ ∞ R.metric (ball 0 p.R₂) := by
  have hg := C.smoothg.smoothOn.comp
    (R.h_smooth.prodMk contDiffOn_id) (fun _ hx => p.subset (R.graph_sub hx))
  have hd := R.h_smooth.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)
  have hc (v : X) : ContDiffOn ℝ ∞
      (fun x => ScalarRegion.column (fderiv ℝ R.h x) v) (ball 0 p.R₂) :=
    (hd.clm_apply contDiffOn_const).prodMk contDiffOn_const
  exact contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w =>
    (hg.clm_apply (hc v)).clm_apply (hc w)

theorem frame_ortho {x : X} (hx : (s,x) ∈ p.K) (i j : Fin 3) :
    sliceForm C s x (C.e i.succ (s,x)).2 (C.e j.succ (s,x)).2 = if i = j then 1 else 0 := by
  have he (k : Fin 3) : ScalarRegion.column 0 (C.e k.succ (s,x)).2 = C.e k.succ (s,x) :=
    Prod.ext (C.spatial hx k).symm rfl
  change C.g (s,x) (ScalarRegion.column 0 (C.e i.succ (s,x)).2)
    (ScalarRegion.column 0 (C.e j.succ (s,x)).2) = _
  rw [he i,he j,C.gram_spatial hx]

theorem cut_size {z : ChartPoint → E} (hz : ChartSmooth p.K z) (s : ℝ) :
    size (sliceForm C s) (R.cut s) (fun x => z (s,x))
      (fderiv ℝ (fun x => z (s,x))) ≤ R.cutH1 s z := by
  let μ := (C.μ s).restrict (R.cut s)
  let d (i : Fin 3) (x : X) := ‖C.d i z (s,x)‖
  have hm (i : Fin 3) : AEStronglyMeasurable (d i) μ := by
    have hc : ContinuousOn (fun x => (s,x)) (R.cut s) := continuousOn_const.prodMk continuousOn_id
    exact ((((hz.smoothOn.continuousOn_fderivWithin p.unique (by simp)).clm_apply
      (C.smooth i.succ).smoothOn.continuousOn).norm).comp hc
        (fun _ hx => hx.1.1)).aestronglyMeasurable (R.cut_measurable s)
  have hv := eLpNorm_sum_le (μ := μ) (p := 2) (s := Finset.univ) (f := d)
    (fun i _ => hm i) (by norm_num)
  simp only [d,eLpNorm_norm] at hv
  refine add_le_add le_rfl (le_trans ?_ hv)
  apply eLpNorm_mono_ae
  filter_upwards [ae_restrict_mem (R.cut_measurable s)] with x hx
  rw [length,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    lengthSq_frame (e := fun i => (C.e i.succ (s,x)).2) (frame_ortho hx.1.1),
    Finset.sum_apply,Real.norm_eq_abs]
  simp only [C.horizontal_derivative (hz.smoothOn.of_le (by simp)) hx.1.1]
  exact (Real.sqrt_le_iff.mpr ⟨by positivity,Finset.sum_sq_le_sq_sum_of_nonneg
    fun _ _ => norm_nonneg _⟩).trans (le_abs_self _)

theorem graph_size (z : ChartPoint → E) :
    size R.metric (ball 0 p.RU) (z ∘ R.graph) (fderiv ℝ (z ∘ R.graph)) = R.graphH1 z := by
  have he : R.μU = (ScalarRegion.MetricNorm.measure R.metric).restrict (ball 0 p.RU) := by
    rw [μU,graphVolume,ScalarRegion.MetricNorm.measure,restrict_withDensity measurableSet_ball,
      restrict_withDensity measurableSet_ball,
      Measure.restrict_restrict_of_subset (ball_subset_ball p.outer.le)]
    rfl
  rw [graphH1,he]
  rfl

end Region
end Curvature.SpatialCap
