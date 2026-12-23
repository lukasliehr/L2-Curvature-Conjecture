import Curvature.Restart.Completed.Background.Density
import Curvature.Restart.Completed.Spaces.Equivalence
import Curvature.Restart.Completed.Spaces.Metrics

/-!
# The Hessian in moving frames

For step 4 of `st:restart:completed-wave:spaces`. In an orthonormal frame the array of a tensor of
rank two has the geometric length, which costs one factor `Λ`. The connection term depends
continuously on time in `L²`: on a ball the coefficients converge boundedly, and outside it the
uniform `L³` bound is paired with the `L⁶` tail of the covector.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Restart.Completed

open Chart (Form christoffel)
open Sobolev
open Background (tendsto_eLpNorm_zero)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Λ : ℝ}

section Frame

/-- The array of a tensor of rank two in a frame. -/
def frameArr (e : Fin 3 → Domain 3) (A : Domain 3 →L[ℝ] Domain 3 →L[ℝ] F) :
    Gradient 3 (Gradient 3 F) := WithLp.toLp 2 fun a => WithLp.toLp 2 fun c => A (e a) (e c)

theorem frameArr_axis (A : Domain 3 →L[ℝ] Domain 3 →L[ℝ] F) : frameArr axis A = arr₂ A := rfl

theorem frameArr_sub (e : Fin 3 → Domain 3) (A C : Domain 3 →L[ℝ] Domain 3 →L[ℝ] F) :
    frameArr e (A - C) = frameArr e A - frameArr e C := rfl

theorem frameArr_add (e : Fin 3 → Domain 3) (A C : Domain 3 →L[ℝ] Domain 3 →L[ℝ] F) :
    frameArr e (A + C) = frameArr e A + frameArr e C := rfl

/-- The array in a frame is jointly continuous. -/
theorem frameArr_continuous : Continuous fun z : (Fin 3 → Domain 3) ×
    (Domain 3 →L[ℝ] Domain 3 →L[ℝ] F) => frameArr z.1 z.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c => ?_))
  exact (continuous_snd.clm_apply ((continuous_apply a).comp continuous_fst)).clm_apply
    ((continuous_apply c).comp continuous_fst)

theorem frameArr_measurable {f : Domain 3 → Fin 3 → Domain 3} (hf : Continuous f)
    {A : Domain 3 → Domain 3 →L[ℝ] Domain 3 →L[ℝ] F} (hA : AEStronglyMeasurable A volume) :
    AEStronglyMeasurable (fun x => frameArr (f x) (A x)) volume :=
  frameArr_continuous.comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hA)

/-- In an orthonormal frame the array has the geometric length. -/
theorem norm_frameArr {B : Form (Domain 3)} {e : Fin 3 → Domain 3}
    (he : ∀ a c, B (e a) (e c) = if a = c then 1 else 0) (A : Domain 3 →L[ℝ] Domain 3 →L[ℝ] F) :
    ‖frameArr e A‖ = length₂ B A := by
  have hi : LinearIndependent ℝ e := by
    refine linearIndependent_iff'.mpr fun s w hw a ha => ?_
    have h := congrArg (fun v => B v (e a)) hw
    simpa only [map_sum,map_smul,sum_apply,smul_apply,he,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',ha,if_true,map_zero,zero_apply] using h
  let b := basisOfLinearIndependentOfCardEqFinrank hi (by simp)
  have hb (a) : b a = e a := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hi _) a
  have ho : Observer.OrthoFrame B.toBilinForm b := fun a c => by
    rw [hb,hb]
    exact he a c
  rw [length₂,pair₂_frame ho,← Real.sqrt_sq (norm_nonneg (frameArr e A))]
  congr 1
  rw [gradient_norm_sq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pair_frame ho,gradient_norm_sq]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [real_inner_self_eq_norm_sq,hb,hb]
  rfl

/-- A frame on the slab in which arrays of rank two cost at most one factor `Λ`. Both the
coordinate basis and smooth orthonormal frames are of this kind. -/
structure BoundedFrame (e : ℝ → Domain 3 → Fin 3 → Domain 3) (r b Λ : ℝ) : Prop where
  continuous : ContinuousOn (fun z : ℝ × Domain 3 => e z.1 z.2) (Icc r b ×ˢ univ)
  bound : ∀ t ∈ Icc r b, ∀ x, ∀ A : Domain 3 →L[ℝ] Domain 3 →L[ℝ] ℂ,
    ‖frameArr (e t x) A‖ ≤ Λ * ‖arr₂ A‖

/-- An orthonormal frame of the leaf metrics which is smooth on the closed slab. -/
structure LeafFrame (g : ℝ → Domain 3 → Form (Domain 3)) (e : ℝ → Domain 3 → Fin 3 → Domain 3)
    (r b : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Domain 3 => e z.1 z.2) (Icc r b ×ˢ univ)
  orthonormal : ∀ t ∈ Icc r b, ∀ x a c, g t x (e t x a) (e t x c) = if a = c then 1 else 0

variable {g : ℝ → Domain 3 → Form (Domain 3)} {e : ℝ → Domain 3 → Fin 3 → Domain 3} {r b : ℝ}

theorem BoundedFrame.slice_continuous (he : BoundedFrame e r b Λ) {t : ℝ} (ht : t ∈ Icc r b) :
    Continuous (e t) :=
  continuousOn_univ.mp (he.continuous.comp (f := fun x : Domain 3 => (t,x)) (by fun_prop)
    fun x _ => ⟨ht,mem_univ x⟩)

theorem LeafFrame.bounded (he : LeafFrame g e r b) (h : LeafMetrics g r b Λ) :
    BoundedFrame e r b Λ where
  continuous := he.smooth.continuousOn
  bound t ht x A := by
    rw [norm_frameArr (he.orthonormal t ht x)]
    exact ((h.elliptic t ht x).length₂_bounds A).2

theorem axis_bounded (h : LeafMetrics g r b Λ) : BoundedFrame (fun _ _ => axis) r b Λ where
  continuous := continuousOn_const
  bound _ _ _ A := by
    rw [frameArr_axis]
    exact le_mul_of_one_le_left (norm_nonneg _) (h.elliptic r (left_mem_Icc.mpr h.lt.le) 0).one_le

end Frame

section Product

/-- Products with one factor bounded in `L³` which tends to zero locally boundedly. -/
theorem product_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {a : ι → Domain 3 → ℝ} {q : Domain 3 → ℝ} {M : ℝ≥0∞} (hM : M ≠ ⊤) (hq : MemLp q 6 volume)
    (hm : ∀ᶠ t in l, AEStronglyMeasurable (a t) volume)
    (ha : ∀ᶠ t in l, eLpNorm (a t) 3 volume ≤ M)
    (hb : ∀ R : ℝ, ∃ C : ℝ, ∀ᶠ t in l, ∀ x, ‖x‖ ≤ R → ‖a t x‖ ≤ C)
    (h₀ : ∀ x, Tendsto (fun t => a t x) l (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => a t x * q x) 2 volume) l (𝓝 0) := by
  haveI : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  let S := fun R : ℝ => {x : Domain 3 | R < ‖x‖}
  have hS (R : ℝ) : MeasurableSet (S R) := measurableSet_lt measurable_const measurable_norm
  have ht := tendsto_eLpNorm_tail (by norm_num) (by norm_num) hq S hS fun R x hx => hx.le
  have ht' := ENNReal.Tendsto.const_mul (a := M) ht (.inr hM)
  rw [mul_zero] at ht'
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hε' : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨R,hR⟩ := (ht'.eventually (gt_mem_nhds hε')).exists
  obtain ⟨C,hC⟩ := hb R
  have hq₂ : MemLp ((S R)ᶜ.indicator q) 2 volume := by
    refine (memLp_indicator_iff_restrict (hS R).compl).mpr ?_
    have hv : volume (S R)ᶜ ≠ ⊤ := by
      refine ((measure_mono fun x hx => ?_).trans_lt
        (measure_closedBall_lt_top (x := (0 : Domain 3)) (r := R))).ne
      simpa [S,Metric.mem_closedBall] using hx
    haveI : IsFiniteMeasure (volume.restrict (S R)ᶜ) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hv.lt_top⟩
    exact (hq.restrict _).mono_exponent (by norm_num)
  have h₁ : Tendsto (fun t => eLpNorm (fun x => a t x * (S R)ᶜ.indicator q x) 2 volume) l
      (𝓝 0) := by
    refine tendsto_eLpNorm_zero two_ne_zero ENNReal.ofNat_ne_top (hq₂.norm.const_mul C)
      (hm.mono fun t h => h.mul hq₂.1) (hC.mono fun t h => .of_forall fun x => ?_)
      (.of_forall fun x => ?_)
    · rw [norm_mul]
      by_cases hx : x ∈ S R
      · rw [indicator_of_notMem (by simpa using hx),norm_zero,mul_zero,mul_zero]
      · exact mul_le_mul_of_nonneg_right (h x (not_lt.mp hx)) (norm_nonneg _)
    · simpa using (h₀ x).mul_const ((S R)ᶜ.indicator q x)
  filter_upwards [hm,ha,h₁.eventually (gt_mem_nhds hε')] with t h₂ h₃ h₄
  have hs : (fun x => a t x * q x) = (fun x => a t x * (S R)ᶜ.indicator q x) +
      fun x => a t x * (S R).indicator q x := by
    funext x
    rw [Pi.add_apply,← mul_add]
    congr 1
    exact (congrFun (indicator_compl_add_self (S R) q) x).symm
  have h₅ : eLpNorm (fun x => a t x * (S R).indicator q x) 2 volume ≤
      M * eLpNorm q 6 (volume.restrict (S R)) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict (hS R)]
    exact (eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) (hq.1.indicator (hS R)) h₂).trans
      (mul_le_mul_left h₃ _)
  rw [hs]
  refine (eLpNorm_add_le (h₂.mul hq₂.1) (h₂.mul (hq.1.indicator (hS R))) (by norm_num)).trans ?_
  exact (add_le_add h₄.le (h₅.trans hR.le)).trans_eq (ENNReal.add_halves ε)

end Product

end Curvature.Restart.Completed
