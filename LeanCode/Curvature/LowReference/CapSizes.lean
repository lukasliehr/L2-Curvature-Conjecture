import Curvature.Extension.DatumNorms.Sizes
import Curvature.Sobolev.ThreeSmooth

/-!
# Restriction and normalization of the Cartesian cap

Lemma `st:fm180-4:cap-sizes`. In the labels `x = X/4` a derivative of order `a` gains the factor
`4^a` and the change of variables gives `4^{-3/2}`. The weights at `x` and `4x` differ by a factor
of at most four, which only matters for the exponent minus one of the metric itself. On the unit
ball the weights are at least `1/2`. All bounds hold for extended sizes, so no finiteness is needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.LowReference.CapSizes

open Extension.DatumNorms
open Mixed (unitIndex)
open Sobolev (axis classicalGradient)
open Weighted

local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

variable {F g k : X → Mat₃} {z : X → ℝ} {δ q : ℝ} {α : Index}

/-- The metric `g(4x)` in the normalized labels. -/
def scaledMetric (g : X → Mat₃) (x : X) : Mat₃ := g ((4:ℝ) • x)

/-- The second form `4 q k(4x)` in the normalized labels with the sign q. -/
def scaledSecond (q : ℝ) (k : X → Mat₃) (x : X) : Mat₃ := (4 * q) • k ((4:ℝ) • x)

/-! ### Derivatives and changes of variables -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}

private theorem derivs_smooth (hf : ContDiff ℝ ∞ f) (α : Index) :
    ContDiff ℝ ∞ (Mixed.derivs axis α f) :=
  contDiffOn_univ.mp (Mixed.smooth_derivs axis hf.contDiffOn isOpen_univ α)

private theorem derivs_next (hf : ContDiff ℝ ∞ f) (α : Index) (i : Fin 3) (x : X) :
    Mixed.derivs axis (α + unitIndex i) f x = fderiv ℝ (Mixed.derivs axis α f) x (axis i) :=
  Mixed.derivs_step axis hf.contDiffOn isOpen_univ α i (mem_univ x)

/-- The chain rule for a dilation and a multiple of the values. -/
theorem derivs_dilate (hf : ContDiff ℝ ∞ f) (a c : ℝ) (α : Index) (x : X) :
    Mixed.derivs axis α (fun y => a • f (c • y)) x =
      (a * c ^ degree α) • Mixed.derivs axis α f (c • x) := by
  have hc : ContDiff ℝ ∞ fun y : X => a • f (c • y) :=
    (hf.comp (contDiff_const_smul c)).const_smul a
  induction α using Mixed.index_induction generalizing x with
  | base => simp only [Mixed.derivs_zero, degree_zero, pow_zero, mul_one]
  | step α i ih =>
    have hd : DifferentiableAt ℝ (fun y : X => Mixed.derivs axis α f (c • y)) x :=
      ((derivs_smooth hf α).comp (contDiff_const_smul c)).differentiable (by simp) x
    rw [derivs_next hc, derivs_next hf, funext ih, fderiv_fun_const_smul hd, smul_apply,
      fderiv_comp_smul, smul_apply, smul_smul, degree_step, pow_succ, mul_assoc]

theorem derivs_unit (hf : ContDiff ℝ ∞ f) (c : E) (i : Fin 3) (x : X) :
    Mixed.derivs axis (unitIndex i) (fun y => f y - c) x = fderiv ℝ f x (axis i) := by
  have h := derivs_next (hf.sub contDiff_const : ContDiff ℝ ∞ fun y => f y - c) 0 i x
  rw [zero_add] at h
  rw [h, Mixed.derivs_zero, fderiv_sub_const]

theorem gradient_dilate (f : X → E) (c : ℝ) (x : X) :
    classicalGradient (fun y => f (c • y)) x = c • classicalGradient f (c • x) :=
  PiLp.ext fun i => by
    change fderiv ℝ (fun y => f (c • y)) x (axis i) = c • fderiv ℝ f (c • x) (axis i)
    rw [fderiv_comp_smul]
    rfl

/-- The norm of the gradient is at most the sum of the norms of the partial derivatives. -/
theorem gradient_sum (hf : ContDiff ℝ ∞ f) : eLpNorm (classicalGradient f) 2 volume ≤
    ∑ i : Fin 3, eLpNorm (fun x => fderiv ℝ f x (axis i)) 2 volume := by
  have hc (i : Fin 3) : Continuous fun x => ‖fderiv ℝ f x (axis i)‖ :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).norm
  have h₁ : eLpNorm (classicalGradient f) 2 volume ≤
      ∑ i : Fin 3, eLpNorm (fun x => ‖fderiv ℝ f x (axis i)‖) 2 volume := by
    refine le_trans (eLpNorm_mono_real fun x => ?_)
      (eLpNorm_sum_le (fun i _ => (hc i).aestronglyMeasurable) (by norm_num))
    rw [PiLp.norm_eq_of_L2, Finset.sum_apply]
    exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩
  exact h₁.trans_eq (Finset.sum_congr rfl fun i _ => eLpNorm_norm _)

/-- A continuous field with vanishing weighted norm vanishes. -/
theorem weighted_zero {w : X → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x) (hf : Continuous f)
    (h : eLpNorm (fun x => w x • f x) 2 volume = 0) (x : X) : f x = 0 := by
  have hc : Continuous fun x => w x • f x := hw.smul hf
  have he := (eLpNorm_eq_zero_iff hc.aestronglyMeasurable (by norm_num)).mp h
  have hz := congrFun ((hc.ae_eq_iff_eq volume continuous_zero).mp he) x
  rw [Pi.zero_apply, smul_eq_zero] at hz
  exact hz.resolve_left (hp x).ne'

end General

theorem partial_dilate (hF : ContDiff ℝ ∞ F) (a c : ℝ) (α : Index) (x : X) :
    partialOf α (fun y => a • F (c • y)) x = (a * c ^ degree α) • partialOf α F (c • x) :=
  derivs_dilate hF a c α x

theorem partial_unit (hF : ContDiff ℝ ∞ F) (i : Fin 3) (x : X) :
    partialOf (unitIndex i) (fun y => F y - euclidean) x = fderiv ℝ F x (axis i) :=
  derivs_unit hF euclidean i x

/-- The substitution `X = 4x` in an `L²` norm. -/
theorem dilate_norm {E : Type*} [NormedAddCommGroup E] (G : X → E) :
    eLpNorm (fun x => G ((4:ℝ) • x)) 2 volume = ENNReal.ofReal (1/8) * eLpNorm G 2 volume := by
  have he : MeasurableEmbedding fun x : X => (4:ℝ) • x :=
    (Homeomorph.smulOfNeZero (4:ℝ) (by norm_num)).measurableEmbedding
  have hm : Measure.map (fun x : X => (4:ℝ) • x) volume =
      ENNReal.ofReal (1/64) • (volume : Measure X) := by
    rw [Measure.map_addHaar_smul volume (by norm_num : (4:ℝ) ≠ 0)]
    have hd : Module.finrank ℝ X = 3 := by simp [X]
    rw [hd]
    norm_num
  have hs : ENNReal.ofReal (1/64) ^ (1 / (2:ℝ≥0∞)).toReal = ENNReal.ofReal (1/8) := by
    rw [show (1 / (2:ℝ≥0∞)).toReal = 1/2 by simp,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow,
      show (1/64:ℝ) = (1/8)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine (he.eLpNorm_map_measure (g := G) (p := 2) (μ := volume)).symm.trans ?_
  rw [hm, eLpNorm_smul_measure_of_ne_top (by norm_num), hs, smul_eq_mul]

/-! ### The weights -/

/-- The comparisons `z(4x)/4 ≤ z(x) ≤ z(4x)` of a positive weight. -/
structure Dilates (z : X → ℝ) : Prop where
  pos : ∀ x, 0 < z x
  lower : ∀ x, z x ≤ z ((4:ℝ) • x)
  upper : ∀ x, z ((4:ℝ) • x) ≤ 4 * z x

private theorem norm_four (x : X) : ‖(4:ℝ) • x‖ = 4 * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]

theorem base_dilates : Dilates base where
  pos := base_pos
  lower x := by
    rw [base, base, norm_four]
    linarith [norm_nonneg x]
  upper x := by
    rw [base, base, norm_four]
    linarith [norm_nonneg x]

theorem smoothBase_dilates : Dilates smoothBase where
  pos := smoothBase_pos
  lower x := by
    rw [smoothBase, smoothBase, norm_four]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x])
  upper x := by
    rw [smoothBase, smoothBase, norm_four]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow 4 (√_), Real.sq_sqrt (by positivity)]
    nlinarith [norm_nonneg x]

/-- The ratio of the weights with the exponent of the metric. -/
theorem Dilates.metric_power (h : Dilates z) (a : ℕ) (x : X) :
    z x ^ ((a:ℝ) - 1) ≤ (if a = 0 then 4 else 1) * z ((4:ℝ) • x) ^ ((a:ℝ) - 1) := by
  have h₁ := h.pos x
  have h₂ := h.pos ((4:ℝ) • x)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [if_pos rfl, Nat.cast_zero, zero_sub, Real.rpow_neg_one, Real.rpow_neg_one,
      ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h₁ h₂, one_mul]
    exact h.upper x
  · rw [if_neg ha.ne', one_mul]
    have : (1:ℝ) ≤ a := by exact_mod_cast ha
    exact Real.rpow_le_rpow h₁.le (h.lower x) (by linarith)

/-- One term in the normalized labels. -/
theorem part_dilate (hF : ContDiff ℝ ∞ F) (hz : ∀ x, 0 < z x) (a : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, z x ^ ((degree α : ℝ) - δ - 3/2) ≤
      C * z ((4:ℝ) • x) ^ ((degree α : ℝ) - δ - 3/2)) :
    part z δ (fun x => a • F ((4:ℝ) • x)) α ≤
      ENNReal.ofReal (C * |a| * 4 ^ degree α / 8) * part z δ F α := by
  let G : X → Mat₃ := fun y => z y ^ ((degree α : ℝ) - δ - 3/2) • partialOf α F y
  have hn : part z δ (fun x => a • F ((4:ℝ) • x)) α ≤
      ENNReal.ofReal (C * |a| * 4 ^ degree α) * eLpNorm (fun x => G ((4:ℝ) • x)) 2 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 2
    have h₁ := Real.rpow_pos_of_pos (hz x) ((degree α : ℝ) - δ - 3/2)
    have h₂ := Real.rpow_pos_of_pos (hz ((4:ℝ) • x)) ((degree α : ℝ) - δ - 3/2)
    rw [partial_dilate hF, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h₁.le,
      Real.norm_of_nonneg h₂.le, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < 4 ^ degree α)]
    calc _ ≤ (C * z ((4:ℝ) • x) ^ ((degree α : ℝ) - δ - 3/2)) *
          (|a| * 4 ^ degree α * ‖partialOf α F ((4:ℝ) • x)‖) :=
        mul_le_mul_of_nonneg_right (h x) (by positivity)
      _ = _ := by ring
  refine hn.trans_eq ?_
  rw [dilate_norm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_one_div]
  rfl

private theorem power_eq (j : ℕ) : (4:ℝ) ^ ((j:ℝ) + 1/2) = 2 * 4 ^ j := by
  rw [Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
    show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num), mul_comm]

theorem metric_part (hz : Dilates z) (hg : ContDiff ℝ ∞ g) {j : ℕ} (hα : degree α ≤ j + 2) :
    part z (-1/2) (fun x => scaledMetric g x - euclidean) α ≤
      ENNReal.ofReal (4 ^ ((j:ℝ) + 1/2)) * part z (-1/2) (fun x => g x - euclidean) α := by
  have hh : ContDiff ℝ ∞ fun x => g x - euclidean := hg.sub contDiff_const
  have he : ((degree α : ℝ) - -1/2 - 3/2) = (degree α : ℝ) - 1 := by ring
  have h := part_dilate (F := fun x => g x - euclidean) (z := z) (δ := -1/2) (α := α) hh hz.pos 1
    (C := if degree α = 0 then 4 else 1) (by split_ifs <;> norm_num) fun x => by
      rw [he]
      exact hz.metric_power _ x
  simp only [one_smul] at h
  refine h.trans ?_
  gcongr
  rw [power_eq, abs_one, mul_one]
  have hp : (1:ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  split_ifs with h₀
  · rw [h₀]
    linarith
  · have h₁ : (4:ℝ) ^ degree α ≤ 4 ^ (j+2) := pow_le_pow_right₀ (by norm_num) hα
    rw [pow_add] at h₁
    linarith

theorem second_part (hz : Dilates z) (hk : ContDiff ℝ ∞ k) (hq : |q| = 1) {j : ℕ}
    (hα : degree α ≤ j + 1) : part z (-3/2) (scaledSecond q k) α ≤
      ENNReal.ofReal (4 ^ ((j:ℝ) + 1/2)) * part z (-3/2) k α := by
  have he : ((degree α : ℝ) - -3/2 - 3/2) = (degree α : ℝ) := by ring
  have h := part_dilate (z := z) (δ := -3/2) (α := α) hk hz.pos (4*q) (C := 1) zero_le_one
    fun x => by
      rw [he, one_mul]
      exact Real.rpow_le_rpow (hz.pos x).le (hz.lower x) (Nat.cast_nonneg _)
  refine h.trans ?_
  gcongr
  rw [power_eq, abs_mul, hq, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have h₁ : (4:ℝ) ^ degree α ≤ 4 ^ (j+1) := pow_le_pow_right₀ (by norm_num) hα
  rw [pow_succ] at h₁
  linarith

/-! ### The sizes -/

private theorem buffer_le {G : X → Mat₃} {r : ℕ} {C : ℝ≥0∞}
    (h : ∀ α : JetIndex r, part base δ G α.val ≤ C * part base δ F α.val) :
    bufferSize G r δ ≤ C * bufferSize F r δ := by
  rw [bufferSize, bufferSize, Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ => h α

private theorem reference_scaled {G : X → Mat₃} {r : ℕ} {C : ℝ≥0∞}
    (h : ∀ α : JetIndex r, part smoothBase δ G α.val ≤ C * part smoothBase δ F α.val) :
    referenceSize G r δ ≤ C * referenceSize F r δ := by
  have hs : ∑ α : JetIndex r, part smoothBase δ G α.val ^ 2 ≤
      C ^ 2 * ∑ α : JetIndex r, part smoothBase δ F α.val ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ => by
      rw [← mul_pow]
      exact pow_le_pow_left' (h α) 2
  refine (ENNReal.rpow_le_rpow hs (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two, one_div,
    ENNReal.rpow_rpow_inv two_ne_zero, referenceSize, one_div]

/-- The buffer size and the reference size in the normalized labels. -/
theorem scaled_sizes (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (hq : |q| = 1) (j : ℕ) :
    datumSize bufferSize (scaledMetric g) (scaledSecond q k) j ≤
        ENNReal.ofReal (4 ^ ((j:ℝ) + 1/2)) * datumSize bufferSize g k j ∧
      datumSize referenceSize (scaledMetric g) (scaledSecond q k) j ≤
        ENNReal.ofReal (4 ^ ((j:ℝ) + 1/2)) * datumSize referenceSize g k j := by
  simp only [datumSize, mul_add]
  exact ⟨add_le_add
      (buffer_le fun α => metric_part base_dilates hg (mem_indices.mp α.property))
      (buffer_le fun α => second_part base_dilates hk hq (mem_indices.mp α.property)),
    add_le_add
      (reference_scaled fun α => metric_part smoothBase_dilates hg (mem_indices.mp α.property))
      (reference_scaled fun α => second_part smoothBase_dilates hk hq
        (mem_indices.mp α.property))⟩

/-! ### The unit ball -/

private theorem square_root_sum {ι : Type*} [Fintype ι] (a : ι → ℝ≥0∞) :
    (∑ i, a i ^ 2) ^ (1/2:ℝ) ≤ ∑ i, a i := by
  have h : ∑ i, a i ^ 2 ≤ (∑ i, a i) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => zero_le
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_two, one_div, ENNReal.rpow_rpow_inv two_ne_zero]

/-- The weights on the unit ball are at least `1/2`. -/
theorem ball_size (hF : ContDiff ℝ ∞ F) (hδ : δ ≤ -1/2) (r : ℕ) :
    unweightedNorm (ball 1) r F ≤ 2 * bufferSize F r δ := by
  refine (square_root_sum _).trans ?_
  rw [bufferSize, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hd := derivative_classical (Ω := ball 1) (s := degree α.val) (f := F)
    (hF.of_le (mod_cast le_top)).contDiffOn le_rfl
  rw [eLpNorm_congr_ae hd]
  have hb : ∀ᵐ x ∂vol (ball 1), ‖partialOf α.val F x‖ ≤
      2 * ‖base x ^ ((degree α.val : ℝ) - δ - 3/2) • partialOf α.val F x‖ := by
    refine ae_restrict_of_forall_mem (ball 1).isOpen.measurableSet fun x hx => ?_
    have hx' : ‖x‖ < 1 := hx
    have h₁ : 1 ≤ base x := by
      rw [base]
      linarith [norm_nonneg x]
    have h₂ : base x ≤ 2 := by
      rw [base]
      linarith
    have ha : (0:ℝ) ≤ degree α.val := Nat.cast_nonneg _
    have hp : 1/2 ≤ base x ^ ((degree α.val : ℝ) - δ - 3/2) :=
      calc (1/2:ℝ) ≤ (base x)⁻¹ := by
            rw [one_div]
            exact inv_anti₀ (base_pos x) h₂
        _ = base x ^ (-1:ℝ) := (Real.rpow_neg_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
    rw [norm_smul, Real.norm_of_nonneg (by linarith), ← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hb 2).trans ?_
  rw [ENNReal.ofReal_ofNat]
  gcongr
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- The buffer size does not see the sign. -/
theorem sign_size (hk : ContDiff ℝ ∞ k) (hq : |q| = 1) (r : ℕ) (δ : ℝ) :
    bufferSize (fun x => q • k x) r δ = bufferSize k r δ := by
  refine Finset.sum_congr rfl fun α _ => eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
  have h := partial_dilate hk q 1 α.val x
  simp only [one_smul, one_pow, mul_one] at h
  rw [h, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs q, hq, one_mul]

/-! ### The first derivatives and the zero case -/

/-- The gradient of the metric is bounded by the buffer size with the weight exponent zero. -/
theorem gradient_size (hg : ContDiff ℝ ∞ g) : eLpNorm (classicalGradient g) 2 volume ≤
    bufferSize (fun x => g x - euclidean) 2 (-1/2) := by
  let u : Fin 3 → JetIndex 2 := fun i => ⟨unitIndex i, mem_indices.mpr (by rw [degree_unit]; simp)⟩
  have hu : Function.Injective u := fun i j h => by
    have he : unitIndex i = unitIndex (d := 3) j := congrArg Subtype.val h
    by_contra hn
    have := congrFun he i
    simp [unitIndex, hn] at this
  have h₂ (i : Fin 3) : eLpNorm (fun x => fderiv ℝ g x (axis i)) 2 volume =
      part base (-1/2) (fun x => g x - euclidean) (u i).val := by
    refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
    have he : ((degree (unitIndex (d := 3) i) : ℝ) - -1/2 - 3/2) = 0 := by
      rw [degree_unit]
      norm_num
    change _ = ‖base x ^ ((degree (unitIndex i) : ℝ) - -1/2 - 3/2) • partialOf (unitIndex i) _ x‖
    rw [he, Real.rpow_zero, one_smul, partial_unit hg]
  refine (gradient_sum hg).trans ((Finset.sum_congr rfl fun i _ => h₂ i).le.trans ?_)
  rw [bufferSize, ← tsum_fintype (L := .unconditional _), ← tsum_fintype (L := .unconditional _)]
  exact ENNReal.tsum_comp_le_tsum_of_injective hu
    fun α => part base (-1/2) (fun x => g x - euclidean) α.val

theorem scaled_gradient (g : X → Mat₃) (x : X) :
    classicalGradient (scaledMetric g) x = (4:ℝ) • classicalGradient g ((4:ℝ) • x) :=
  gradient_dilate g 4 x

/-- A smooth field of zero size vanishes. -/
theorem zero_size (hF : ContDiff ℝ ∞ F) {r : ℕ} (h : bufferSize F r δ = 0) (x : X) : F x = 0 := by
  have h₀ : part base δ F 0 = 0 :=
    (Finset.sum_eq_zero_iff.mp h) (zeroIndex r) (Finset.mem_univ _)
  have hb : Continuous base := continuous_const.add continuous_norm
  exact weighted_zero (hb.rpow_const fun x => .inl (base_pos x).ne')
    (fun x => Real.rpow_pos_of_pos (base_pos x) _) hF.continuous h₀ x

/-- **Restriction and normalization of the Cartesian cap.** The bounds hold for the extended
sizes, so they include the case of infinite sizes. -/
theorem cap_sizes (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (hq : q = -1 ∨ q = 1) :
    datumSize bufferSize (scaledMetric g) (scaledSecond q k) 0 ≤
        2 * datumSize bufferSize g k 0 ∧
      (∀ j : ℕ, datumSize bufferSize (scaledMetric g) (scaledSecond q k) j ≤
        ENNReal.ofReal (4 ^ ((j:ℝ) + 1/2)) * datumSize bufferSize g k j) ∧
      (∀ j : ℕ, datumSize referenceSize (scaledMetric g) (scaledSecond q k) j ≤
        ENNReal.ofReal (4 ^ ((j:ℝ) + 1/2)) * datumSize referenceSize g k j) ∧
      unweightedNorm (ball 1) 2 (fun x => g x - euclidean) +
          unweightedNorm (ball 1) 1 (fun x => q • k x) ≤ 2 * datumSize bufferSize g k 0 ∧
      eLpNorm (classicalGradient (scaledMetric g)) 2 volume ≤
        ENNReal.ofReal (1/2) * datumSize bufferSize g k 0 ∧
      (datumSize bufferSize g k 0 = 0 → (∀ x, g x = euclidean) ∧ ∀ x, k x = 0) := by
  have hq' : |q| = 1 := by rcases hq with rfl | rfl <;> norm_num
  have hh : ContDiff ℝ ∞ fun x => g x - euclidean := hg.sub contDiff_const
  have hs (j : ℕ) := scaled_sizes hg hk hq' j
  refine ⟨?_, fun j => (hs j).1, fun j => (hs j).2, ?_, ?_, fun h => ?_⟩
  · have h := (hs 0).1
    rwa [power_eq, pow_zero, mul_one, ENNReal.ofReal_ofNat] at h
  · rw [datumSize, mul_add]
    refine add_le_add (ball_size hh le_rfl 2) ?_
    have h := ball_size (hk.const_smul q) (by norm_num : (-3/2:ℝ) ≤ -1/2) 1
    exact h.trans_eq (congrArg _ (sign_size hk hq' 1 _))
  · have h₁ : eLpNorm (classicalGradient (scaledMetric g)) 2 volume ≤
        ENNReal.ofReal 4 * eLpNorm (fun x => classicalGradient g ((4:ℝ) • x)) 2 volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 2
      rw [scaled_gradient, norm_smul, Real.norm_of_nonneg (by norm_num)]
    refine h₁.trans ?_
    rw [dilate_norm, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
      show (4 * (1/8) : ℝ) = 1/2 by norm_num]
    gcongr
    exact (gradient_size hg).trans le_self_add
  · obtain ⟨h₁, h₂⟩ := add_eq_zero.mp h
    exact ⟨fun x => sub_eq_zero.mp (zero_size hh h₁ x), fun x => zero_size hk h₂ x⟩

end Curvature.LowReference.CapSizes
