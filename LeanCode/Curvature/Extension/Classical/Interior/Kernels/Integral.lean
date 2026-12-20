import Curvature.Extension.Classical.Interior.Kernels.Regularize
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Smooth regularized convolutions of integrable sources

Regard integration against the fixed L¹ source as a bounded linear
functional of a uniformly bounded kernel. Smoothness of the translated
kernel in the uniform norm transfers to the integral. The bounds are
uniform over the source, the scale, the centre and the derivative order
with the indicated order-dependent constant.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction

noncomputable section

namespace Curvature.Extension.Classical.Interior.Kernels

open Calculus Radial.Translate

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : X → E} {K : X → E →L[ℝ] F}

theorem integrates (hw : Continuous w) (hi : Integrable w) (J : X →ᵇ (E →L[ℝ] F)) :
    Integrable (fun y => J (-y) (w y)) := by
  refine (hi.norm.const_mul ‖J‖).mono'
    ((J.continuous.comp continuous_neg).clm_apply hw).aestronglyMeasurable ?_
  filter_upwards with y
  exact ((J (-y)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (J.norm_coe_le_norm _) (norm_nonneg _))

def integrate (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hw : Continuous w) (hi : Integrable w) : (X →ᵇ (E →L[ℝ] F)) →L[ℝ] F := by
  let L : (X →ᵇ (E →L[ℝ] F)) →ₗ[ℝ] F :=
    { toFun := fun J => ∫ y, J (-y) (w y)
      map_add' := fun J J' => integral_add (integrates hw hi J) (integrates hw hi J')
      map_smul' := fun c J => integral_smul c (fun y => J (-y) (w y)) }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := X →ᵇ (E →L[ℝ] F)) (F := F) L (lpNorm w 1 volume) fun J => ?_
  change ‖∫ y, J (-y) (w y)‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [lpNorm_one_eq_integral_norm hi.1, mul_comm, ← integral_const_mul]
  exact integral_mono (integrates hw hi J).norm (hi.norm.const_mul _) fun y =>
    ((J (-y)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (J.norm_coe_le_norm _) (norm_nonneg _))

theorem integrate_norm (hw : Continuous w) (hi : Integrable w)
    (J : X →ᵇ (E →L[ℝ] F)) : ‖integrate F hw hi J‖ ≤ lpNorm w 1 volume * ‖J‖ := by
  change ‖∫ y, J (-y) (w y)‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [lpNorm_one_eq_integral_norm hi.1, mul_comm, ← integral_const_mul]
  exact integral_mono (integrates hw hi J).norm (hi.norm.const_mul _) fun y =>
    ((J (-y)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (J.norm_coe_le_norm _) (norm_nonneg _))

def convolution (K : X → E →L[ℝ] F) (w : X → E) (x : X) := ∫ y, K (x-y) (w y)

theorem convolution_eq (hs : ContDiff ℝ ∞ K) (hb : BoundedJets K univ)
    (hw : Continuous w) (hi : Integrable w) :
    convolution K w = (integrate F hw hi) ∘ shift hs hb := by
  funext x
  change (∫ y, K (x-y) (w y)) = ∫ y, K (-y + x) (w y)
  simp only [sub_eq_neg_add]

theorem convolution_integrable (hs : ContDiff ℝ ∞ K) (hb : BoundedJets K univ)
    (hw : Continuous w) (hi : Integrable w) (x : X) :
    Integrable (fun y => K (x-y) (w y)) := by
  simpa only [shift_apply, sub_eq_neg_add] using integrates hw hi (shift hs hb x)

theorem convolution_smooth (hs : ContDiff ℝ ∞ K) (hb : BoundedJets K univ)
    (hw : Continuous w) (hi : Integrable w) :
    ContDiff ℝ ∞ (convolution K w) := by
  rw [convolution_eq hs hb hw hi]
  exact (integrate F hw hi).contDiff.comp (shift_smooth hs hb)

theorem convolution_bound (hs : ContDiff ℝ ∞ K) (hb : BoundedJets K univ)
    (hw : Continuous w) (hi : Integrable w) (n : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (hC : ∀ x, ‖iteratedFDeriv ℝ n K x‖ ≤ C) (x : X) :
    ‖iteratedFDeriv ℝ n (convolution K w) x‖ ≤ C * lpNorm w 1 volume := by
  rw [convolution_eq hs hb hw hi, (integrate F hw hi).iteratedFDeriv_comp_left
    (shift_smooth hs hb).contDiffAt (ENat.natCast_le_of_coe_top_le_withTop le_rfl n), mul_comm]
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg lpNorm_nonneg hc) fun v => ?_
  rw [mul_assoc]
  refine (integrate_norm hw hi (iteratedFDeriv ℝ n (shift hs hb) x v)).trans
    (mul_le_mul_of_nonneg_left ?_ lpNorm_nonneg)
  exact ((iteratedFDeriv ℝ n (shift hs hb) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (shift_jet_bound hs hb n hc hC x)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _))

section Family

variable {c b : ℝ} {q : ℕ} {K : Radial.Dir → X → E →L[ℝ] F}

def family (q : ℕ) (c b : ℝ) (K : Radial.Dir → X → E →L[ℝ] F)
    (u : Radial.Dir → X → E) (x : X) :=
  ∑ a, convolution (regular q c b (K a)) (u a) x

theorem regular_bounded (hc : 0 < c) (hb : 0 < b) (hs : ∀ a z, z ≠ 0 → ContDiffAt ℝ ∞ (K a) z)
    (hh : ∀ a, Radial.Homogeneous (-(q : ℤ)) (K a)) (a : Radial.Dir) :
    BoundedJets (regular q c b (K a)) univ := by
  obtain ⟨C, _, hC⟩ := regular_uniform hc (hs a) (hh a)
  exact ⟨fun n => C n * (b ^ (q + n))⁻¹, fun n x _ => hC n b hb x⟩

theorem family_smooth (hc : 0 < c) (hb : 0 < b) (hs : ∀ a z, z ≠ 0 → ContDiffAt ℝ ∞ (K a) z)
    (hh : ∀ a, Radial.Homogeneous (-(q : ℤ)) (K a))
    {u : Radial.Dir → X → E} (hu : ∀ a, Continuous (u a)) (hi : ∀ a, Integrable (u a)) :
    ContDiff ℝ ∞ (family q c b K u) :=
  ContDiff.sum (f := fun a => convolution (regular q c b (K a)) (u a)) fun a _ =>
    convolution_smooth (regular_smooth hc (hs a) q b) (regular_bounded hc hb hs hh a)
      (hu a) (hi a)

theorem family_uniform (hc : 0 < c) (hs : ∀ a z, z ≠ 0 → ContDiffAt ℝ ∞ (K a) z)
    (hh : ∀ a, Radial.Homogeneous (-(q : ℤ)) (K a)) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ (b M : ℝ), 0 < b → ∀ u : Radial.Dir → X → E,
      (∀ a, Continuous (u a)) → (∀ a, Integrable (u a)) →
      (∀ a, lpNorm (u a) 1 volume ≤ M) → ∀ n : ℕ, ∀ x,
      ‖iteratedFDeriv ℝ n (family q c b K u) x‖ ≤ C n * (b ^ (q + n))⁻¹ * M := by
  choose C hC h using fun a => regular_uniform hc (hs a) (hh a)
  refine ⟨fun n => ∑ a, C a n, fun n => Finset.sum_nonneg fun a _ => hC a n,
    fun b M hb u hu hi hM n x => ?_⟩
  let V (a : Radial.Dir) := convolution (regular q c b (K a)) (u a)
  have hc' (a) : ContDiff ℝ ∞ (V a) := convolution_smooth (regular_smooth hc (hs a) q b)
    (regular_bounded hc hb hs hh a) (hu a) (hi a)
  change ‖iteratedFDeriv ℝ n (fun x => ∑ a, V a x) x‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (f := V) (fun a _ => ((hc' a).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffAt), Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have ha := mul_nonneg (hC a n) (show 0 ≤ (b ^ (q + n))⁻¹ by positivity)
  exact (convolution_bound (regular_smooth hc (hs a) q b) (regular_bounded hc hb hs hh a)
    (hu a) (hi a) n ha (h a n b hb) x).trans (mul_le_mul_of_nonneg_left (hM a) ha)

end Family
end Curvature.Extension.Classical.Interior.Kernels
