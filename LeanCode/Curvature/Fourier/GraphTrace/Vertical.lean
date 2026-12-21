import Curvature.Fourier.GraphTrace.Lines

/-!
# The Sobolev map into continuous vertical lines

For `st:fourier:graph-trace`, extend the whole-line assignment into
the Bochner space of bounded continuous functions. The trace product
and fourth norm estimates hold for the norm of the entire line.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real ContDiff Topology Distributions BoundedContinuousFunction
noncomputable section

namespace Curvature.Fourier.GraphTrace
open Sobolev (L2Class Domain Hs axis Gradient classicalGradient S₃ S₃_pos)
open HyperplaneTrace (Test Model time function smooth vertical compact constant constant_sq
  constant_nonneg)
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

theorem integrated_bound {n : ℕ} (hn : n = 2 ∨ n = 4) (φ : Test (1+d) E) :
    eLpNorm (line φ) n volume ^ n ≤
      ENNReal.ofReal ((n:ℝ)/2) * (eLpNorm φ (2*(n-1 : ℕ)) volume ^ (n-1) *
        eLpNorm (vertical φ) 2 volume) := by
  have hp : 0 < n-1 := by omega
  have hi : eLpNorm (integrand φ n) 1 volume ≤
      eLpNorm φ (2*(n-1 : ℕ)) volume ^ (n-1) * eLpNorm (vertical φ) 2 volume := by
    have hh := eLpNorm_smul_le_mul_eLpNorm (μ := volume) (p := 2) (q := 2) (r := 1)
      (f := fun x => ‖vertical φ x‖) (φ := fun x => ‖φ x‖^(n-1))
      (vertical φ).continuous.norm.aestronglyMeasurable
      (φ.continuous.norm.pow _).aestronglyMeasurable
    have he : eLpNorm (fun x => ‖φ x‖^(n-1)) 2 volume =
        eLpNorm φ (2*(n-1 : ℕ)) volume ^ (n-1) := by
      simpa only [Real.rpow_natCast,ENNReal.rpow_natCast,ENNReal.ofReal_natCast] using
        eLpNorm_norm_rpow (μ := volume) (p := 2) φ (Nat.cast_pos.mpr hp)
    rw [he,eLpNorm_norm] at hh
    exact hh
  have hu : Integrable (fun y => ‖line φ y‖^n) :=
    ((line_continuous φ).norm.pow _).integrable_of_hasCompactSupport
      ((line_compact φ).comp_left (g := fun z => ‖z‖^n)
        (by rcases hn with rfl|rfl <;> norm_num))
  have he : ENNReal.ofReal (∫ y, ‖line φ y‖ ^ n) = eLpNorm (line φ) n volume ^ n := by
    rw [ofReal_integral_eq_lintegral_ofReal hu (.of_forall fun _ => by positivity)]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    have hn' := eLpNorm_nnreal_pow_eq_lintegral (f := line φ) (μ := volume)
      (p := (n : ℝ≥0)) (by exact_mod_cast (show n ≠ 0 by omega))
    simpa using hn'.symm
  rw [← he]
  refine (ENNReal.ofReal_le_ofReal (integrated hn φ)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_right (le_trans ?_ hi) _
  rw [eLpNorm_one_eq_lintegral_enorm]
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.norm_eq_abs,ofReal_norm]
  exact enorm_integral_le_lintegral_enorm _

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (M : Model 𝕜 (1+d) E X)

def dt (u : X) : L2Class (1+d) E :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (1+d) => E) (time d)).compLp (M.grad u)

theorem dt_continuous : Continuous (dt M) :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (1+d) => E) (time d)).compLpL 2 volume).continuous.comp
    M.grad_continuous

theorem dt_le (u : X) : ‖dt M u‖ ≤ ‖M.grad u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (1+d) => E)
    (time d)).coeFn_compLp (M.grad u)] with x he
  rw [dt,he]
  exact PiLp.norm_apply_le _ _

theorem dt_weak (u : X) :
    Sobolev.HasWeakDeriv volume ⊤ [axis (time d)] (M.read u) (dt M u) :=
  ((M.weak u).2 (time d)).congr EventuallyEq.rfl
    (ae_restrict_of_ae ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (1+d) => E)
      (time d)).coeFn_compLpL (M.grad u)).symm)

theorem half (u : X) : ‖M.read u‖ * ‖dt M u‖ ≤ 1/2 * ‖u‖^2 := by
  rw [M.identity]
  nlinarith only [sq_nonneg (‖M.read u‖ - ‖dt M u‖),
    pow_le_pow_left₀ (norm_nonneg _) (dt_le M u) 2]

variable [CompleteSpace E]

theorem dt_core (φ : Test (1+d) E) :
    ⇑(dt M (M.core φ)) =ᵐ[volume] vertical φ := by
  refine ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (1+d) => E)
    (time d)).coeFn_compLpL (M.grad (M.core φ))).trans ?_
  exact (M.classical φ).mono fun _ he => congrArg (fun z : Gradient (1+d) E => z (time d)) he

theorem test_product (φ : Test (1+d) E) :
    ‖testLines 𝕜 φ‖^2 ≤ ‖M.read (M.core φ)‖ * ‖dt M (M.core φ)‖ := by
  have hh : eLpNorm (line φ) 2 volume ^ 2 ≤ eLpNorm φ 2 volume * eLpNorm (vertical φ) 2 volume := by
    simpa using integrated_bound (n := 2) (.inl rfl) φ
  rw [← eLpNorm_congr_ae (M.value φ),← eLpNorm_congr_ae (dt_core M φ),
    ← Lp.enorm_def,← Lp.enorm_def,← eLpNorm_congr_ae (line_mem φ 2).coeFn_toLp,← Lp.enorm_def] at hh
  simpa only [ENNReal.toReal_pow,ENNReal.toReal_mul,toReal_enorm] using!
    ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top) hh

theorem test_bound (φ : Test (1+d) E) : ‖testLines 𝕜 φ‖ ≤ constant * ‖M.core φ‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg constant_nonneg (norm_nonneg _))
  rw [mul_pow,constant_sq]
  exact (test_product M φ).trans (half M _)

def lines : X →L[𝕜] L2Class d (ℝ →ᵇ E) := (testLines 𝕜).extendOfNorm M.core

theorem lines_core (φ : Test (1+d) E) : lines M (M.core φ) = testLines 𝕜 φ :=
  LinearMap.extendOfNorm_eq M.dense ⟨_,test_bound M⟩ φ

theorem product (u : X) : ‖lines M u‖^2 ≤ ‖M.read u‖ * ‖dt M u‖ := by
  refine M.dense.induction_on u (isClosed_le ((lines M).continuous.norm.pow 2)
    (M.read.continuous.norm.mul (dt_continuous M).norm)) fun φ => ?_
  rw [lines_core]
  exact test_product M φ

theorem norm_lines : ‖lines M‖ ≤ constant :=
  LinearMap.opNorm_extendOfNorm_le M.dense constant_nonneg (test_bound M)

def fourCost := (4 * S₃^3)^((1/4:ℝ))

theorem fourCost_pos : 0 < fourCost := by
  have h := S₃_pos
  unfold fourCost
  positivity

theorem fourCost_pow : fourCost ^ 4 = 4 * S₃^3 := by
  rw [fourCost,← Real.rpow_mul_natCast (by have := S₃_pos; positivity),
    show (1/4:ℝ)*(4:ℕ) = 1 by norm_num,Real.rpow_one]

theorem test_four (M : Model 𝕜 (1+2) E X) (φ : Test (1+2) E) :
    eLpNorm ⇑(lines M (M.core φ)) 4 volume ≤ ENNReal.ofReal fourCost * ‖M.core φ‖ₑ := by
  rw [lines_core,show testLines 𝕜 φ = (line_mem φ 2).toLp _ from rfl,
    eLpNorm_congr_ae (line_mem φ 2).coeFn_toLp]
  have hi : eLpNorm (line φ) 4 volume ^ 4 ≤
      2 * (eLpNorm φ 6 volume ^ 3 * eLpNorm (vertical φ) 2 volume) := by
    have he := integrated_bound (n := 4) (.inr rfl) φ
    norm_num at he
    exact he
  have hg := Sobolev.sobolev_three_smooth (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
  rw [← eLpNorm_congr_ae (M.classical φ),← Lp.enorm_def] at hg
  have h₆ := hg.trans (mul_le_mul_right (enorm_le_iff_norm_le.mpr (M.grad_bound _)) _)
  have ht : eLpNorm (vertical φ) 2 volume ≤ ‖M.core φ‖ₑ := by
    rw [← eLpNorm_congr_ae (dt_core M φ),← Lp.enorm_def]
    exact enorm_le_iff_norm_le.mpr ((dt_le M _).trans (M.grad_bound _))
  apply (ENNReal.pow_le_pow_left_iff (by decide : (4:ℕ) ≠ 0)).mp
  rw [mul_pow,← ENNReal.ofReal_pow fourCost_pos.le,fourCost_pow,ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_pow S₃_pos.le]
  exact hi.trans ((mul_le_mul' (by norm_num : (2:ℝ≥0∞) ≤ 4)
    (mul_le_mul' (ENNReal.pow_le_pow_left h₆) ht)).trans_eq (by ring))

theorem four (M : Model 𝕜 (1+2) E X) (u : X) :
    eLpNorm ⇑(lines M u) 4 volume ≤ ENNReal.ofReal fourCost * ‖u‖ₑ := by
  obtain ⟨z,hz,hs⟩ := mem_closure_iff_seq_limit.mp (M.dense u)
  choose φ hφ using hz
  have hv := tendstoInMeasure_of_tendsto_Lp (((lines M).continuous.tendsto _).comp hs)
  by_contra! hh
  obtain ⟨C,hC,hC'⟩ := exists_between hh
  have hc : Tendsto (fun n => ENNReal.ofReal fourCost * ‖z n‖ₑ) atTop
      (𝓝 (ENNReal.ofReal fourCost * ‖u‖ₑ)) :=
    by simpa only [ENNReal.ofReal_mul fourCost_pos.le,ofReal_norm] using
      ENNReal.tendsto_ofReal (hs.norm.const_mul fourCost)
  refine hC'.not_ge (eLpNorm_le_of_tendstoInMeasure ?_ hv (fun n => (Lp.memLp _).1))
  filter_upwards [hc.eventually (gt_mem_nhds hC)] with n hn
  change eLpNorm ⇑(lines M (z n)) _ _ ≤ _
  rw [← hφ] at hn ⊢
  exact (test_four M _).trans hn.le

end Curvature.Fourier.GraphTrace
