import Curvature.Optical.ParallelFrame.Ray
import Curvature.DivCurl.Recovery.Sobolev.Kato
import Curvature.Sharp.Frame.Density
import Curvature.Sharp.Setting.Mixed

/-!
# Scalar lengths and suprema on closed rays

For `st:fm096-1:ray-sup` the pointwise supremum over all times,
including both caps, agrees with the essential supremum. The squared
length is smooth even where the length may fail to be differentiable.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Optical.RaySup

open Sharp (X time slab xt)
open ParallelFrame (increment ray_continuous)
open DivCurl.Recovery
open Kato (regularize)

abbrev Field := ℝ × X → ℝ
def strip (s : ℝ) : Set (ℝ × X) := Icc 0 s ×ˢ univ
def maximum (s : ℝ) (f : Field) (x : X) := ⨆ t ∈ Icc 0 s, ‖f (t,x)‖ₑ
def initial (f : Field) (x : X) := f (0,x)
def dt (s : ℝ) (f : Field) (z : ℝ × X) := derivWithin (fun t => f (t,z.2)) (Icc 0 s) z.1

variable {s : ℝ} {f g : Field}

theorem mem_strip (s : ℝ) : ∀ᵐ z ∂slab s, z ∈ strip s :=
  (Measure.quasiMeasurePreserving_fst.ae
    (show ∀ᵐ t ∂time s, t ∈ Icc 0 s from ae_restrict_mem measurableSet_Icc)).mono
    fun _ hz => ⟨hz,mem_univ _⟩

theorem measurable (hf : ContinuousOn f (strip s)) : AEStronglyMeasurable f (slab s) := by
  rw [slab,time,Measure.restrict_prod_eq_prod_univ]
  exact hf.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

theorem ray {F : Type*} [TopologicalSpace F] {f : ℝ × X → F}
    (hf : ContinuousOn f (strip s)) (x : X) :
    ContinuousOn (fun t => f (t,x)) (Icc 0 s) :=
  hf.comp (f := fun t => (t,x)) (continuousOn_id.prodMk continuousOn_const)
    (fun _ ht => ⟨ht,mem_univ _⟩)

theorem slice (hf : ContinuousOn f (strip s)) {t : ℝ} (ht : t ∈ Icc 0 s) :
    Continuous (fun x => f (t,x)) :=
  hf.comp_continuous (f := fun x => (t,x)) (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht,mem_univ _⟩)

theorem ray_deriv (hf : ContDiffOn ℝ 1 f (strip s)) (x : X) :
    ContDiffOn ℝ 1 (fun t => f (t,x)) (Icc 0 s) :=
  hf.comp (f := fun t => (t,x)) (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ ht => ⟨ht,mem_univ _⟩)

theorem has_dt (hf : ContDiffOn ℝ 1 f (strip s)) {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) :
    HasDerivWithinAt (fun r => f (r,x)) (dt s f (t,x)) (Icc 0 s) t :=
  ((ray_deriv hf x).differentiableOn one_ne_zero t ht).hasDerivWithinAt

theorem maximum_measurable (hs : 0 < s) (hf : ContinuousOn f (strip s)) :
    Measurable (maximum s f) := by
  unfold maximum
  simp only [← ofReal_norm]
  exact Sharp.Frame.measurable_timeSup (f := fun z => ‖f z‖) hs hf.norm

theorem maximum_eq (hs : 0 < s) (hf : ContinuousOn f (strip s)) (x : X) :
    eLpNorm (fun t => f (t,x)) ⊤ (time s) = maximum s f x := by
  rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  exact Sharp.Frame.time_essSup hs (ray hf x).enorm

theorem xt_eq (hs : 0 < s) (hf : ContinuousOn f (strip s)) (p : ℝ≥0∞) :
    xt s p ⊤ f = eLpNorm (maximum s f) p volume := by
  simp only [xt,maximum_eq hs hf]

theorem maximum_ge {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) (f : Field) :
    ‖f (t,x)‖ₑ ≤ maximum s f x := le_iSup₂_of_le t ht le_rfl

theorem sq_norm {Y F : Type*} [MeasurableSpace Y] [ENorm F]
    (μ : Measure Y) (u : Y → F) : eLpNorm u 2 μ ^ 2 = ∫⁻ y, ‖u y‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := μ) (p := 2) two_ne_zero

theorem fourth_norm {Y F : Type*} [MeasurableSpace Y] [ENorm F]
    (μ : Measure Y) (u : Y → F) : eLpNorm u 4 μ ^ 4 = ∫⁻ y, ‖u y‖ₑ ^ 4 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := μ) (p := 4) (by norm_num)

theorem time_increment (hs : 0 < s)
    (hf : ContDiffOn ℝ 1 f (strip s)) (hg : ContinuousOn g (strip s))
    (hb : ∀ z ∈ strip s, |dt s f z| ≤ g z)
    {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) :
    f (t,x) ≤ initial f x + ∫ r, g (r,x) ∂time s := by
  have hh := increment ht zero_le_one (ray hg x)
    (fun r hr => (abs_nonneg _).trans (hb (r,x) ⟨hr,mem_univ _⟩))
    (fun _ hr => has_dt hf hr x)
    ((ray_deriv hf x).continuousOn_derivWithin (uniqueDiffOn_Icc hs) le_rfl)
    (fun r hr => by rw [Real.norm_eq_abs,one_mul]; exact hb (r,x) ⟨hr,mem_univ _⟩)
  rw [one_mul,Real.norm_eq_abs] at hh
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hh)

structure TimeControl (s : ℝ) (f g : Field) : Prop where
  duration : 0 < s
  length : ∀ z ∈ strip s, 0 ≤ f z
  speed : ∀ z ∈ strip s, 0 ≤ g z
  continuous : ContinuousOn f (strip s)
  derivative : ContinuousOn g (strip s)
  smooth : ContDiffOn ℝ 1 (fun z => f z ^ 2) (strip s)
  metric : ∀ z ∈ strip s, |dt s (fun q => f q^2) z| ≤ 2 * f z * g z

namespace TimeControl
variable (d : TimeControl s f g)
include d

theorem regular {δ : ℝ} (hδ : 0 < δ) :
    ContDiffOn ℝ 1 (regularize f δ) (strip s) :=
  ((d.smooth.add contDiffOn_const).sqrt
    (fun z _ => show f z^2 + δ^2 ≠ 0 by positivity)).sub contDiffOn_const

theorem rate {δ : ℝ} (hδ : 0 < δ) (z : ℝ × X) (hz : z ∈ strip s) :
    |dt s (regularize f δ) z| ≤ g z := by
  let a := Real.sqrt (f z^2 + δ^2)
  have hp : 0 < a := by unfold a; positivity
  have hh := (((has_dt d.smooth hz.1 z.2).add_const (δ^2)).sqrt
    (show f z^2 + δ^2 ≠ 0 by positivity)).sub_const δ
  have he : dt s (regularize f δ) z = dt s (fun q => f q^2) z / (2*a) :=
    hh.derivWithin (uniqueDiffOn_Icc d.duration _ hz.1)
  rw [he,abs_div,abs_of_pos (by positivity : 0 < 2*a),div_le_iff₀ (by positivity),mul_comm (g z)]
  exact (d.metric _ hz).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
      (le_add_of_nonneg_right (sq_nonneg _))) (by norm_num)) (d.speed _ hz))

theorem increment {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) :
    f (t,x) ≤ initial f x + ∫ r, g (r,x) ∂time s := by
  refine le_of_tendsto_of_tendsto' (Kato.limit (d.length (t,x) ⟨ht,mem_univ _⟩))
    ((Kato.limit (d.length (0,x) ⟨left_mem_Icc.mpr d.duration.le,mem_univ _⟩)).add_const _) ?_
  intro n
  exact time_increment d.duration (d.regular (by positivity))
    d.derivative (d.rate (by positivity)) ht x

end TimeControl
end Curvature.Optical.RaySup
