import Curvature.Analysis.Partition
import Curvature.ProductSlab.Atoms.NullForm.Divergence

/-!
# The slice inequality for functions without compact support

First step of `st:fd163-1:linear-band`. The bound `‖v‖₆ ≤ K‖dv‖₂` for compactly supported v holds
with the same constant for every smooth u in `L²`. Multiply by the cutoffs `χ(x/L)`. The additional
term is at most `C‖u‖₂/L`, and Fatou's lemma gives the limit. No comparison factor remains.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Wave (Point)
open Wave.Normal

/-- One smooth compactly supported function on the space gives cutoffs `χ_L` which converge to one,
with derivatives of size `C/L`. -/
theorem exists_cutoffs : ∃ (χ : ℕ → Space → ℝ) (C : ℝ), 0 ≤ C ∧
    (∀ L, ContDiff ℝ ∞ (χ L) ∧ HasCompactSupport (χ L) ∧ ∀ x, χ L x ∈ Icc (0:ℝ) 1) ∧
    (∀ L x, ‖fderiv ℝ (χ L) x‖ ≤ C / (L + 1)) ∧ ∀ x, ∀ᶠ L in atTop, χ L x = 1 := by
  obtain ⟨φ,h₁,h₂,h₃,-,⟨W,-,hW,h₄⟩,-⟩ := euclidean_cutoff
    (isCompact_closedBall (0 : Space) 1) (Metric.isOpen_ball (x := (0 : Space)) (ε := 2))
    (Metric.closedBall_subset_ball one_lt_two)
  obtain ⟨C,hC⟩ := (h₁.continuous_fderiv (by simp)).bounded_above_of_compact_support (h₃.fderiv ℝ)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hL (L : ℕ) : (0:ℝ) < L + 1 := by positivity
  let ι (L : ℕ) (x : Space) : Space := ((L:ℝ) + 1)⁻¹ • x
  refine ⟨fun L x => φ (ι L x),C,hC₀,fun L => ⟨h₁.comp (contDiff_const_smul _),
    h₃.comp_homeomorph (Homeomorph.smulOfNeZero _ (inv_ne_zero (hL L).ne')),fun x => h₂ _⟩,
    fun L x => ?_,fun x => ?_⟩
  · have h₅ : HasFDerivAt (ι L) (((L:ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ Space) x :=
      (((L:ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ Space).hasFDerivAt
    have h₆ := ((h₁.differentiable (by simp) (ι L x)).hasFDerivAt.comp x h₅).fderiv
    change ‖fderiv ℝ (φ ∘ ι L) x‖ ≤ _
    rw [h₆,ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id,norm_smul,norm_inv,
      Real.norm_of_nonneg (hL L).le,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hC _) (hL L).le
  · obtain ⟨N,hN⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop N] with L hN'
    refine h₄ _ (hW ?_)
    rw [mem_closedBall_zero_iff,norm_smul,norm_inv,Real.norm_of_nonneg (hL L).le,
      inv_mul_le_one₀ (hL L)]
    have : (N:ℝ) ≤ L := by exact_mod_cast hN'
    linarith

variable {S : ℝ} {P : Product S}

/-- The frame vectors are bounded by the comparison of the slice metric with the Euclidean one. -/
theorem Product.Regular.frame_le {Λ : ℝ} (h : P.Regular Λ) {p : Point 3} (hp : p ∈ strip 0 S)
    (i : Fin 3) : ‖P.e i p‖ ≤ √Λ := by
  have hE := h.elliptic hp
  have h₁ := hE.lower (P.e i p)
  have h₂ : P.leaf p (P.e i p) (P.e i p) = 1 := by
    have := P.orthonormal hp i i
    rwa [if_pos rfl] at this
  rw [h₂,inv_mul_le_iff₀ (zero_lt_one.trans_le hE.one_le),mul_one] at h₁
  exact Real.le_sqrt_of_sq_le h₁

/-- The slice inequality for smooth functions in `L²`, with the constant for compact supports. -/
theorem Product.Estimates.sobolev_smooth {ψ : Partition} {A : Point 3 → Entries} {K Λ : ℝ}
    (h : P.Estimates ψ A K) (hP : P.Regular Λ) {t : ℝ} (ht : t ∈ Icc 0 S) {u : Space → ℂ}
    (hu : ContDiff ℝ ∞ u) (h₂ : eLpNorm u 2 (P.μ t) < ⊤) :
    eLpNorm u 6 (P.μ t) ≤ ENNReal.ofReal K * P.sliceNorm 2 (P.grad fun p => u p.2) t := by
  obtain ⟨χ,C,hC,hχ,hχ',hχ₁⟩ := exists_cutoffs
  let v (L : ℕ) (x : Space) : ℂ := χ L x • u x
  let c (L : ℕ) : ℝ := 2 * √Λ * C / (L + 1)
  have hv (L : ℕ) : ContDiff ℝ ∞ (v L) := (hχ L).1.smul hu
  have hc (L : ℕ) : 0 ≤ c L := by positivity
  have hcu : ContDiffOn ℝ ∞ (fun p : Point 3 => u p.2) (strip 0 S) :=
    (hu.comp contDiff_snd).contDiffOn
  have hG := slice_smooth (P.grad_smooth hcu) ht
  have hp (L : ℕ) (x : Space) : ‖P.grad (fun p => v L p.2) (t,x)‖ₑ ≤
      ‖P.grad (fun p => u p.2) (t,x)‖ₑ + ENNReal.ofReal (c L) * ‖u x‖ₑ := by
    have hd (i : Fin 3) : P.d i (fun p => v L p.2) (t,x) =
        χ L x • P.d i (fun p => u p.2) (t,x) + fderiv ℝ (χ L) x (P.e i (t,x)) • u x := by
      have h₃ := (((hχ L).1.differentiable (by simp) x).hasFDerivAt.smul
        (hu.differentiable (by simp) x).hasFDerivAt).fderiv
      exact DFunLike.congr_fun h₃ (P.e i (t,x))
    let r : PiLp 2 fun _ : Fin 3 => ℂ :=
      WithLp.toLp 2 fun i => fderiv ℝ (χ L) x (P.e i (t,x)) • u x
    have he : P.grad (fun p => v L p.2) (t,x) = χ L x • P.grad (fun p => u p.2) (t,x) + r :=
      PiLp.ext fun i => hd i
    have hr : ‖r‖ ≤ c L * ‖u x‖ := by
      have h₄ (i : Fin 3) : ‖r i‖ ≤ √Λ * C / (L + 1) * ‖u x‖ := by
        change ‖fderiv ℝ (χ L) x (P.e i (t,x)) • u x‖ ≤ _
        rw [norm_smul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine ((fderiv ℝ (χ L) x).le_opNorm _).trans ((mul_le_mul (hχ' L x)
          (hP.frame_le ⟨ht,mem_univ x⟩ i) (norm_nonneg _) (by positivity)).trans_eq ?_)
        ring
      have h₅ : ‖r‖ ^ 2 ≤ (c L * ‖u x‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc ∑ i, ‖r i‖ ^ 2 ≤ ∑ _i : Fin 3, (√Λ * C / (L + 1) * ‖u x‖) ^ 2 :=
              Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h₄ i) 2
          _ ≤ (c L * ‖u x‖) ^ 2 := by
              rw [Fin.sum_const,nsmul_eq_mul]
              have : (c L * ‖u x‖) ^ 2 = 4 * (√Λ * C / (L + 1) * ‖u x‖) ^ 2 := by
                change (2 * √Λ * C / (L + 1) * ‖u x‖) ^ 2 = _
                ring
              rw [this]
              exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h₅
    have h₆ : ‖P.grad (fun p => v L p.2) (t,x)‖ ≤
        ‖P.grad (fun p => u p.2) (t,x)‖ + c L * ‖u x‖ := by
      rw [he]
      refine (norm_add_le _ _).trans (add_le_add ?_ hr)
      rw [norm_smul,Real.norm_of_nonneg ((hχ L).2.2 x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hχ L).2.2 x).2
    rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (hc L),
      ← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h₆
  have hn (L : ℕ) : eLpNorm (v L) 6 (P.μ t) ≤ ENNReal.ofReal K *
      (P.sliceNorm 2 (P.grad fun p => u p.2) t +
        ENNReal.ofReal (c L) * eLpNorm u 2 (P.μ t)) := by
    refine (h.sobolev t ht (v L) (hv L) (hχ L).2.1.smul_right).trans (mul_le_mul_right ?_ _)
    have h₃ : P.sliceNorm 2 (P.grad fun p => v L p.2) t ≤ eLpNorm
        (fun x => ‖P.grad (fun p => u p.2) (t,x)‖ₑ + ENNReal.ofReal (c L) * ‖u x‖ₑ) 2 (P.μ t) :=
      eLpNorm_mono_enorm fun x => by
        rw [enorm_eq_self]
        exact hp L x
    refine h₃.trans ((eLpNorm_add_le hG.continuous.aestronglyMeasurable.enorm.aestronglyMeasurable
      (hu.continuous.aestronglyMeasurable.enorm.const_mul _).aestronglyMeasurable
      one_le_two).trans (le_of_eq ?_))
    rw [eLpNorm_enorm]
    refine congrArg (P.sliceNorm 2 (P.grad fun p => u p.2) t + ·) ?_
    have h₄ := eLpNorm_const_smul (c L) (fun x => ‖u x‖) 2 (P.μ t)
    rw [eLpNorm_norm,Real.enorm_of_nonneg (hc L)] at h₄
    rw [← h₄]
    refine eLpNorm_congr_enorm_ae (.of_forall fun x => ?_)
    rw [enorm_eq_self,Pi.smul_apply,smul_eq_mul,enorm_mul,Real.enorm_of_nonneg (hc L),enorm_norm]
  have hl : Tendsto (fun L => ENNReal.ofReal K * (P.sliceNorm 2 (P.grad fun p => u p.2) t +
      ENNReal.ofReal (c L) * eLpNorm u 2 (P.μ t))) atTop
      (𝓝 (ENNReal.ofReal K * P.sliceNorm 2 (P.grad fun p => u p.2) t)) := by
    have h₃ : Tendsto c atTop (𝓝 0) := by
      have h₄ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * √Λ * C)
      rw [mul_zero] at h₄
      exact h₄.congr fun L => mul_one_div _ _
    have h₅ := ENNReal.Tendsto.mul_const (b := eLpNorm u 2 (P.μ t))
      (ENNReal.tendsto_ofReal h₃) (Or.inr h₂.ne)
    rw [ENNReal.ofReal_zero,zero_mul] at h₅
    have h₆ := (tendsto_const_nhds (x := P.sliceNorm 2 (P.grad fun p => u p.2) t)).add h₅
    rw [add_zero] at h₆
    exact ENNReal.Tendsto.const_mul h₆ (Or.inr ENNReal.ofReal_ne_top)
  have hF : eLpNorm u 6 (P.μ t) ≤ liminf (fun L => eLpNorm (v L) 6 (P.μ t)) atTop :=
    Lp.eLpNorm_lim_le_liminf_eLpNorm (fun L => (hv L).continuous.aestronglyMeasurable) u
      (.of_forall fun x => tendsto_const_nhds.congr' (by
        filter_upwards [hχ₁ x] with L hL
        change u x = χ L x • u x
        rw [hL,one_smul]))
  exact hF.trans ((liminf_le_liminf (.of_forall hn)).trans_eq hl.liminf_eq)

end Curvature.ProductSlab.FixedPhase
