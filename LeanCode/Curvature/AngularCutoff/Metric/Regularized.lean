import Curvature.AngularCutoff.Metric.Contraction

/-!
# Regularized length of a smooth section

Lemma `st:fm135-1:regularized-norm`. For a smooth section the squared length is
smooth with derivative `2 Re⟨DY,Y⟩`. The scalar chain rule at the positive
number `|Y|² + a²` and Cauchy--Schwarz give the derivative bound, and summation
over an orthonormal basis in the derivative slot gives the bound of the full
lengths. The statement applies to real and Hermitian metric bundles, and to
their tensor products and duals with the induced connections.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.AngularCutoff.Metric
open DivCurl.Recovery.Kato (regularize)

variable {𝕜 E H M : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)]

/-- The regularized length `(|Y|² + a²)^(1/2) - a`. -/
def length (Y : ∀ x, V x) (a : ℝ) (x : M) : ℝ := √(‖Y x‖ ^ 2 + a ^ 2) - a

variable (C : Compatible 𝕜 I V) {Y : ∀ x, V x} {a : ℝ}

include C in
/-- The squared length and its derivative. -/
theorem square {p : M} (hY : C.Smooth Y p) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => ‖Y x‖ ^ 2) p ∧ ∀ v : TangentSpace I p,
      mvfderiv I (fun x => ‖Y x‖ ^ 2) p v = 2 * RCLike.re (inner 𝕜 (C.D Y p v) (Y p)) := by
  let L : 𝕜 →L[ℝ] ℝ := RCLike.reCLM
  have hs := C.inner_smooth hY hY
  have he : (fun x => ‖Y x‖ ^ 2) = L ∘ fun x => inner 𝕜 (Y x) (Y x) :=
    funext fun x => norm_sq_eq_re_inner (𝕜 := 𝕜) (Y x)
  rw [he]
  refine ⟨L.contDiff.comp_contMDiffAt hs, fun v => ?_⟩
  have h := mfderiv_comp_apply p L.differentiableAt.mdifferentiableAt hs.differentiable v
  rw [mfderiv_eq_fderiv, L.fderiv] at h
  refine h.trans ?_
  change RCLike.re (rate I (fun x => inner 𝕜 (Y x) (Y x)) p v) = _
  rw [C.inner_rate hY hY, map_add, inner_re_symm (Y p), two_mul]

include C in
/-- **Lemma** `st:fm135-1:regularized-norm`. The finite family in the last
clause may be any orthonormal basis for a metric in the derivative slot. -/
theorem regularized (hY : ∀ p, C.Smooth Y p) (ha : 0 < a) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (length Y a) ∧
    (∀ x, 0 ≤ length Y a x ∧ length Y a x ≤ ‖Y x‖) ∧
    (∀ (p : M) (v : TangentSpace I p), mvfderiv I (length Y a) p v =
        RCLike.re (inner 𝕜 (C.D Y p v) (Y p)) / √(‖Y p‖ ^ 2 + a ^ 2) ∧
      |mvfderiv I (length Y a) p v| ≤ ‖C.D Y p v‖) ∧
    ∀ (p : M) {ι : Type*} [Fintype ι] (e : ι → TangentSpace I p),
      √(∑ i, mvfderiv I (length Y a) p (e i) ^ 2) ≤ √(∑ i, ‖C.D Y p (e i)‖ ^ 2) := by
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => ‖Y x‖ ^ 2) := fun p => (square C (hY p)).1
  have hd (p : M) (v : TangentSpace I p) : mvfderiv I (length Y a) p v =
      RCLike.re (inner 𝕜 (C.D Y p v) (Y p)) / √(‖Y p‖ ^ 2 + a ^ 2) :=
    Optical.RegularizedLength.derivative hs ha p v ((square C (hY p)).2 v)
  have hb (p : M) (v : TangentSpace I p) : |mvfderiv I (length Y a) p v| ≤ ‖C.D Y p v‖ := by
    have hr : 0 < √(‖Y p‖ ^ 2 + a ^ 2) := by positivity
    rw [hd, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    refine ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨Optical.RegularizedLength.smooth hs ha, fun x => ⟨?_, ?_⟩,
    fun p v => ⟨hd p v, hb p v⟩, fun p ι _ e => ?_⟩
  · exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
  · rw [length, sub_le_iff_le_add]
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    nlinarith [mul_nonneg (norm_nonneg (Y x)) ha.le]
  · refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb p (e i)) 2

/-- Zero value and Lipschitz bound of the fibre map `F ↦ (|F|² + ε²)^(1/2) - ε`. -/
theorem fibre {X : Type*} [SeminormedAddCommGroup X] {ε : ℝ} (hε : 0 < ε) :
    √(‖(0 : X)‖ ^ 2 + ε ^ 2) - ε = 0 ∧
    LipschitzWith 1 (fun F : X => √(‖F‖ ^ 2 + ε ^ 2) - ε) := by
  refine ⟨by rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hε.le, sub_self],
    LipschitzWith.of_dist_le_mul fun F G => ?_⟩
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right]
  refine le_trans ?_ (abs_norm_sub_norm_le F G)
  set r := √(‖F‖ ^ 2 + ε ^ 2)
  set s := √(‖G‖ ^ 2 + ε ^ 2)
  have hr : ‖F‖ ≤ r := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hs : ‖G‖ ≤ s := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hr₀ : 0 < r := by positivity
  have hs₀ : 0 < s := by positivity
  have he : (r - s) * (r + s) = (‖F‖ - ‖G‖) * (‖F‖ + ‖G‖) := by
    have h₁ : r ^ 2 = ‖F‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
    have h₂ : s ^ 2 = ‖G‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
    linear_combination h₁ - h₂
  refine le_of_mul_le_mul_right ?_ (add_pos hr₀ hs₀)
  rw [← abs_of_pos (add_pos hr₀ hs₀), ← abs_mul, he, abs_mul, abs_of_pos (add_pos hr₀ hs₀),
    abs_of_nonneg (add_nonneg (norm_nonneg F) (norm_nonneg G))]
  exact mul_le_mul_of_nonneg_left (add_le_add hr hs) (abs_nonneg _)

end Curvature.AngularCutoff.Metric
