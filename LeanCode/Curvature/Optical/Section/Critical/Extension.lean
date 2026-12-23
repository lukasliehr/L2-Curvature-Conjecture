import Curvature.Initial.FirstOrder.Metric.Array
import Curvature.Optical.Lapse.Trace.Array
import Curvature.Optical.Section.Critical.Embeddings
import Curvature.Optical.ShortNull.Leaf
import Curvature.Sobolev.ThreeCutoff

/-!
# The critical Euclidean inequality without compact support

First half of the proof of Lemma `st:fd145-1:critical-leaf`. The dilated cutoffs of a `C¹`
function `G` in `L²` with gradient in `L^{3/2}` have compact support, and the cutoff derivative
contributes at most `‖∇χ_R‖₆ ‖G‖₂`, which decays like `R^{-1/2}`. Fatou's lemma gives the
critical inequality for `G`. The transverse power estimate at the exponents 2, 3 and 3/2 then
bounds the restriction of `G` to every plane.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Section.Critical
open Heat.Plane (X)
open Sobolev (Domain axis classicalGradient cutoffR cutoffError annulus cutoffGradientBound)

variable {S : ℝ} {G : Domain 3 → ℝ}

/-- The sixth norm of the gradient of a dilated cutoff decays like `R^{-1/2}`. -/
theorem cutoff_six {R : ℝ} (hR : 0 < R) : eLpNorm (classicalGradient (cutoffR R)) 6 volume ≤
    ENNReal.ofReal (cutoffGradientBound * (28 * Real.pi / 3) ^ (1/6:ℝ) * R ^ (-(1/2:ℝ))) := by
  have hb := Sobolev.cutoffGradientBound_nonneg
  calc
    _ ≤ eLpNorm ((annulus R).indicator (fun _ => R⁻¹ * cutoffGradientBound)) 6 volume := by
      apply eLpNorm_mono
      intro x
      by_cases hx : x ∈ annulus R
      · rw [indicator_of_mem hx,Real.norm_of_nonneg (by positivity)]
        exact Sobolev.cutoffR_gradient_bound hR _
      · rw [indicator_of_notMem hx,Sobolev.cutoffR_gradient_off hR hx,norm_zero,norm_zero]
    _ = _ := by
      rw [eLpNorm_indicator_const (Sobolev.annulus_measurable R) (by norm_num) (by finiteness),
        Real.enorm_of_nonneg (by positivity),Sobolev.annulus_volume hR,ENNReal.toReal_ofNat,
        ← ENNReal.ofReal_pow hR.le,← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast,
        ← Real.rpow_mul hR.le,← Real.rpow_neg_one R]
      have h : R ^ (-1:ℝ) * R ^ ((3:ℕ) * (1/6:ℝ)) = R ^ (-(1/2:ℝ)) := by
        rw [← Real.rpow_add hR]
        norm_num
      rw [← h]
      ring

/-- The gradient of a truncation consists of the truncated gradient and the cutoff error. -/
theorem truncation_gradient (hG : ContDiff ℝ 1 G) (R : ℝ) (x : Domain 3) :
    classicalGradient (fun y => cutoffR R y * G y) x =
      cutoffR R x • classicalGradient G x + cutoffError R G x := by
  ext j
  have h := ((((Sobolev.cutoffR_smooth R).of_le (by simp)).differentiable
    (one_ne_zero) x).hasFDerivAt.mul ((hG.differentiable one_ne_zero x).hasFDerivAt)).fderiv
  change fderiv ℝ (fun y => cutoffR R y * G y) x (axis j) =
    cutoffR R x * fderiv ℝ G x (axis j) + fderiv ℝ (cutoffR R) x (axis j) * G x
  refine (DFunLike.congr_fun h (axis j)).trans ?_
  change cutoffR R x * fderiv ℝ G x (axis j) + G x * fderiv ℝ (cutoffR R) x (axis j) = _
  ring

/-- The truncated critical inequality, with the error of order `R^{-1/2}`. -/
theorem truncation_bound (hS : GradientConstant S) (hG : ContDiff ℝ 1 G) {R : ℝ} (hR : 0 < R) :
    eLpNorm (fun x => cutoffR R x * G x) 3 volume ≤ ENNReal.ofReal S *
      (eLpNorm (classicalGradient G) (3/2) volume +
        ENNReal.ofReal (cutoffGradientBound * (28 * Real.pi / 3) ^ (1/6:ℝ) * R ^ (-(1/2:ℝ))) *
          eLpNorm G 2 volume) := by
  have hχ : ContDiff ℝ 1 (cutoffR R) := (Sobolev.cutoffR_smooth R).of_le (by simp)
  have hm : AEStronglyMeasurable (classicalGradient G) volume :=
    (Sobolev.classicalGradient_continuous hG).aestronglyMeasurable
  have hc : AEStronglyMeasurable (classicalGradient (cutoffR R)) volume :=
    (Sobolev.classicalGradient_continuous hχ).aestronglyMeasurable
  have he : AEStronglyMeasurable (cutoffError R G) volume := by
    refine Continuous.aestronglyMeasurable ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    exact ((PiLp.continuous_apply 2 _ j).comp
      (Sobolev.classicalGradient_continuous hχ)).mul hG.continuous
  refine (hS.bound _ (hχ.mul hG) ((Sobolev.cutoffR_compact hR).mul_right)).trans
    (mul_le_mul_right ?_ _)
  rw [show classicalGradient (fun y => cutoffR R y * G y) =
    (fun x => cutoffR R x • classicalGradient G x) + cutoffError R G from
      funext (truncation_gradient hG R)]
  refine (eLpNorm_add_le (hχ.continuous.aestronglyMeasurable.smul hm) he ?_).trans
    (add_le_add ?_ ?_)
  · rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
  · refine eLpNorm_mono fun x => ?_
    change ‖cutoffR R x • classicalGradient G x‖ ≤ _
    have h₀ : 0 ≤ cutoffR R x := Sobolev.cutoff_nonneg _
    rw [norm_smul,Real.norm_of_nonneg h₀]
    exact mul_le_of_le_one_left (norm_nonneg _) (Sobolev.cutoff_le_one _)
  · refine le_trans ?_ (mul_le_mul_left (cutoff_six hR) _)
    have hh := Lapse.holder (μ := (volume : Measure (Domain 3))) (p := 6) (q := 2) (r := 3/2)
      (𝕜 := ℝ) (φ := fun x => ‖classicalGradient (cutoffR R) x‖) (f := G) (by
        rw [ENNReal.inv_div (by simp) (by simp),← ENNReal.toReal_eq_toReal_iff'
          (by finiteness) (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness)]
        norm_num) hc.norm hG.continuous.aestronglyMeasurable
    rw [eLpNorm_norm] at hh
    refine le_trans (eLpNorm_mono fun x => ?_) hh
    rw [Sobolev.norm_cutoffError,Pi.smul_apply',norm_smul,norm_norm]

/-- The critical inequality holds for every real `C¹` function in `L²` with gradient in
`L^{3/2}`, with the same constant. -/
theorem gradient_extension (hS : GradientConstant S) (hG : ContDiff ℝ 1 G)
    (h₂ : eLpNorm G 2 volume < ⊤) :
    eLpNorm G 3 volume ≤ ENNReal.ofReal S * eLpNorm (classicalGradient G) (3/2) volume := by
  set c := cutoffGradientBound * (28 * Real.pi / 3) ^ (1/6:ℝ)
  have hR (n : ℕ) : (0:ℝ) < n + 1 := by positivity
  have hl (x : Domain 3) : Tendsto (fun n : ℕ => cutoffR ((n:ℝ) + 1) x * G x) atTop (𝓝 (G x)) := by
    obtain ⟨m,hm⟩ := exists_nat_ge ‖x‖
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono fun n hn => ?_)
    have h : ‖((n:ℝ) + 1)⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hR n)).le,inv_mul_le_iff₀ (hR n),mul_one]
      exact hm.trans (by exact_mod_cast hn.trans (Nat.le_succ n))
    change G x = Sobolev.cutoff _ * G x
    rw [Sobolev.cutoff_one h,one_mul]
  have hf := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 3) (μ := (volume : Measure (Domain 3)))
    (f := fun (n : ℕ) x => cutoffR ((n:ℝ) + 1) x * G x)
    (fun n => ((Sobolev.cutoffR_smooth _).continuous.mul hG.continuous).aestronglyMeasurable) G
    (.of_forall hl)
  refine hf.trans ?_
  have hd : Tendsto (fun n : ℕ => ENNReal.ofReal (c * ((n:ℝ) + 1) ^ (-(1/2:ℝ)))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    rw [← mul_zero c]
    exact ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_mul c
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal S *
      (eLpNorm (classicalGradient G) (3/2) volume +
        ENNReal.ofReal (c * ((n:ℝ) + 1) ^ (-(1/2:ℝ))) * eLpNorm G 2 volume)) atTop
      (𝓝 (ENNReal.ofReal S * (eLpNorm (classicalGradient G) (3/2) volume + 0))) := by
    refine ENNReal.Tendsto.const_mul (tendsto_const_nhds.add ?_) (.inr ENNReal.ofReal_ne_top)
    rw [← zero_mul (eLpNorm G 2 volume)]
    exact ENNReal.Tendsto.mul_const hd (.inr h₂.ne)
  rw [add_zero] at ht
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (.of_forall fun n => truncation_bound hS hG (hR n))

/-- The critical trace on every plane of Euclidean three-space. -/
theorem plane_trace (hS : GradientConstant S) (hG : ContDiff ℝ 1 G)
    (h₂ : eLpNorm G 2 volume < ⊤) (hd : eLpNorm (classicalGradient G) (3/2) volume < ⊤) (v : ℝ) :
    eLpNorm (fun y : X => G (prependTime 2 (v,y))) 2 volume ≤
      ENNReal.ofReal (√(2*S)) * eLpNorm (classicalGradient G) (3/2) volume := by
  have h₃ := gradient_extension hS hG h₂
  have hf : eLpNorm G 3 volume < ⊤ :=
    h₃.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd)
  have hmp := measurePreserving_prependTime 2
  have hp : Real.HolderConjugate (3/2) 3 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hline (y : X) : ContDiff ℝ 1 fun s : ℝ => prependTime 2 (s,y) :=
    (prependTime 2).contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hn : ‖prependTime 2 ((1:ℝ),(0:X))‖ = 1 := by
    have h := ShortNull.prepend_norm ((1:ℝ),(0:X))
    rw [norm_zero] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (by norm_num))
  have key := Lapse.array_trace (μ := (volume : Measure (Domain 3))) (ν := (volume : Measure X))
    (Φ := prependTime 2) (σ := fun t => volume.map fun y => prependTime 2 (t,y)) (u := G)
    (D := fun x => ‖classicalGradient G x‖) (K := 1) (m := 2) (q := 3) (p := 3/2)
    (prependTime 2).continuous.measurable le_rfl
    (by rw [hmp.map_eq,Real.one_rpow,ENNReal.ofReal_one,one_smul])
    (fun t => by rw [ENNReal.ofReal_one,one_smul]) hp le_rfl hG.continuous.norm.measurable
    (by norm_num; exact hf)
    (Sobolev.classicalGradient_continuous hG).norm.measurable.aemeasurable
    (fun y => hG.comp (hline y)) (fun s y => by
      have hl : HasDerivAt (fun t : ℝ => prependTime 2 (t,y)) (prependTime 2 (1,0)) s :=
        (prependTime 2).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk
          (hasDerivAt_const s y))
      have h := ((hG.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hl).deriv
      rw [Real.sqrt_one,one_mul]
      refine (congrArg norm h).trans_le ?_
      refine ((fderiv ℝ G _).le_opNorm _).trans ?_
      rw [hn,mul_one]
      exact Initial.FirstOrder.Metric.op_le_gradient G _) v
  have hm : Measurable fun y : X => prependTime 2 (v,y) :=
    (prependTime 2).continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hs : eLpNorm (fun y : X => G (prependTime 2 (v,y))) 2 volume ^ 2 ≤
      ENNReal.ofReal 2 * eLpNorm G 3 volume * eLpNorm (classicalGradient G) (3/2) volume := by
    rw [lintegral_map (hG.continuous.measurable.enorm.pow_const _) hm] at key
    have he : eLpNorm (fun y : X => G (prependTime 2 (v,y))) 2 volume ^ 2 =
        ∫⁻ y : X, ‖G (prependTime 2 (v,y))‖ₑ ^ (2:ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero (by simp),ENNReal.toReal_ofNat,
        ← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
      norm_num
    rw [he]
    refine key.trans_eq ?_
    rw [eLpNorm_norm,show ENNReal.ofReal (3/2) = 3/2 by
      rw [ENNReal.ofReal_div_of_pos two_pos,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]]
    norm_num
  have hS₀ := hS.pos
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero]
  refine hs.trans ?_
  rw [mul_pow,← ENNReal.ofReal_pow (by positivity),Real.sq_sqrt (by positivity),
    ENNReal.ofReal_mul two_pos.le,sq,mul_assoc,mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← mul_assoc]
  exact mul_le_mul_left h₃ _

end Curvature.Optical.Section.Critical
