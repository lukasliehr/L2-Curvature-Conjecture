import Curvature.LeafInverse.Sobolev
import Curvature.LeafInverse.Source

/-!
# Bounds for the coordinate sources

`st:fd172-1:coordinate-source`. Hölder's inequality with `1/q_p = 1/3 + 1/p` bounds the term with
the divergences `c_i` by `√3 ‖A‖₃ ‖F‖_p`. The density and the lengths of tangent vectors change by
powers of the comparison factor of the metric. The constant is the same for all exponents.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Topology
noncomputable section

namespace Curvature.LeafInverse
open Elliptic.Flat (source source_range)
open Green (Covector)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable matrix weight)
open GlobalChart (metric)
open ReferenceLapse (push push_norm push_continuous)

local notation "I" => 𝓘(ℝ,X)

/-- The constant of the source bounds. For the text it is `3·2⁴`. -/
def sourceCost (Λ : ℝ) : ℝ := 3 * Λ^4

theorem holder_source {p : ℝ} (hp : 3/2 < p) :
    ENNReal.HolderTriple 3 (ENNReal.ofReal p) (ENNReal.ofReal (source p)) := by
  have h₀ : 0 < p := by linarith
  have h₁ : 0 < source p := by linarith [(source_range hp).1]
  constructor
  rw [← ENNReal.ofReal_ofNat 3,← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_inv_of_pos h₀,← ENNReal.ofReal_inv_of_pos h₁,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [source]
  have : 3 + p ≠ 0 := by positivity
  field_simp
  exact add_comm _ _

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {g : BilinearField I M}
    (z : Diffeomorph I I M X ∞) (F : Frame g) (hg : IsRiemannian I g) {σ Λ p : ℝ}
    {f : M → ℝ} {B : M → X}

theorem component_measurable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {B : α → X}
    (hB : AEStronglyMeasurable B μ) (i : Fin 3) : AEStronglyMeasurable (fun x => B x i) μ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hB

/-- The term with the divergences of the frame. -/
def traceTerm (B : M → X) (x : M) : ℝ := ∑ i, F.trace hg i x * B x i

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem traceTerm_abs (x : M) :
    |traceTerm F hg B x| ≤ √(∑ i, F.trace hg i x ^ 2) * ‖B x‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  refine abs_le.mpr ⟨?_,Real.sum_mul_le_sqrt_mul_sqrt _ _ _⟩
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => -F.trace hg i x) (fun i => B x i)
  simp only [neg_mul,Finset.sum_neg_distrib,neg_sq] at h
  unfold traceTerm
  linarith

theorem traceTerm_measurable (hB : AEStronglyMeasurable B (volumeMeasure hg)) :
    AEStronglyMeasurable (traceTerm F hg B) (volumeMeasure hg) :=
  Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (F.trace_continuous hg i).aestronglyMeasurable.mul (component_measurable hB i)

/-- Hölder's inequality for the term with the divergences. -/
theorem traceTerm_norm (hp : 3/2 < p) (hB : AEStronglyMeasurable B (volumeMeasure hg)) :
    eLpNorm (traceTerm F hg B) (ENNReal.ofReal (source p)) (volumeMeasure hg) ≤
      ENNReal.ofReal √3 * eLpNorm (F.rotationSize hg) 3 (volumeMeasure hg) *
        eLpNorm B (ENNReal.ofReal p) (volumeMeasure hg) := by
  haveI := holder_source hp
  let c := fun x => √(∑ i, F.trace hg i x ^ 2)
  have hc : Continuous c := (continuous_finsetSum _ fun i _ =>
    (F.trace_continuous hg i).pow 2).sqrt
  have h₁ : eLpNorm (traceTerm F hg B) (ENNReal.ofReal (source p)) (volumeMeasure hg) ≤
      eLpNorm (c • fun x => ‖B x‖) (ENNReal.ofReal (source p)) (volumeMeasure hg) :=
    eLpNorm_mono fun x => (traceTerm_abs F hg x).trans (le_abs_self _)
  have h₂ : eLpNorm c 3 (volumeMeasure hg) ≤
      ENNReal.ofReal √3 * eLpNorm (F.rotationSize hg) 3 (volumeMeasure hg) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (F.rotationSize_nonneg hg x)]
      exact F.trace_le hg x) 3
  refine h₁.trans ((eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := ENNReal.ofReal p)
    hB.norm hc.aestronglyMeasurable).trans ?_)
  rw [eLpNorm_norm]
  exact mul_le_mul_left h₂ _

section Fields

variable (hΛ : 1 ≤ Λ) (hc : Comparable (metric g z) Λ)
include hΛ hc

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
include hg in
theorem weight_le (y : X) : 0 ≤ weight (metric g z) y ∧ weight (metric g z) y ≤ Λ^2 :=
  ⟨Real.sqrt_nonneg _,(GlobalChart.matrix_bounds z hg hΛ hc y).1.2.trans (rpow_le_square hΛ)⟩

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
include hg in
theorem fieldSource_le (y : X) : ‖fieldSource z F B y‖ ≤ Λ^2 * ‖B (z.symm y)‖ := by
  have hl := zero_lt_one.trans_le hΛ
  have hn := push_norm (g := g) z (fun x => ∑ i, B x i • F.e x i) hl hc (z.symm y)
  rw [z.apply_symm_apply,push_sum] at hn
  have hs : √(g (z.symm y) (∑ i, B (z.symm y) i • F.e (z.symm y) i)
      (∑ i, B (z.symm y) i • F.e (z.symm y) i)) = ‖B (z.symm y)‖ := by
    have h := (F.ortho (z.symm y)).squared (∑ i, B (z.symm y) i • F.e (z.symm y) i)
    have hr (i : Fin 3) : (F.e (z.symm y)).repr
        (∑ i, B (z.symm y) i • F.e (z.symm y) i) i = B (z.symm y) i :=
      congrFun ((F.e (z.symm y)).repr_sum_self _) i
    simp only [hr] at h
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    exact congrArg Real.sqrt h
  rw [hs] at hn
  have hw := (GlobalChart.matrix_bounds z hg hΛ hc y).1.2
  have hw₀ : 0 ≤ weight (metric g z) y := Real.sqrt_nonneg _
  rw [fieldSource,norm_smul,Real.norm_of_nonneg hw₀]
  refine (mul_le_mul hw hn (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_add hl,← Real.rpow_natCast]
  norm_num

/-- Membership and norm of the vector source. -/
theorem fieldSource_mem (hp : 1 ≤ p) (hB : MemLp B (ENNReal.ofReal p) (volumeMeasure hg)) :
    MemLp (fieldSource z F B) (ENNReal.ofReal p) volume ∧
      eLpNorm (fieldSource z F B) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (Λ^4) * eLpNorm B (ENNReal.ofReal p) (volumeMeasure hg) := by
  have hl := zero_lt_one.trans_le hΛ
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hm : AEStronglyMeasurable (fieldSource z F B) volume := by
    refine (MetricWeights.weight_continuous (GlobalChart.riemannian z hg)).aestronglyMeasurable.smul
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_)
    exact (component_measurable ((measurable_iff z hg hΛ hc).mp hB.1) i).smul
      (push_continuous z _ (F.regular_one i)).aestronglyMeasurable
  have h₁ : eLpNorm (fieldSource z F B) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (Λ^2) * eLpNorm (B ∘ z.symm) (ENNReal.ofReal p) volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall (fieldSource_le z F hg hΛ hc)) _
  have h₂ := h₁.trans (mul_le_mul_right ((scalar_norms z hg hΛ hc B hp').1.trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (rpow_le_square hΛ)) _)) _)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← pow_add] at h₂
  exact ⟨⟨hm,h₂.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.2)⟩,h₂⟩

/-- Membership and norm of the scalar source. -/
theorem scalarSource_mem (hσ : σ = 0 ∨ σ = 1)
    (hA : σ = 1 → eLpNorm (F.rotationSize hg) 3 (volumeMeasure hg) ≤ 1) (hp : 3/2 < p)
    (hf : MemLp f (ENNReal.ofReal (source p)) (volumeMeasure hg))
    (hB : MemLp B (ENNReal.ofReal p) (volumeMeasure hg)) :
    MemLp (scalarSource z F hg σ f B) (ENNReal.ofReal (source p)) volume ∧
      eLpNorm (scalarSource z F hg σ f B) (ENNReal.ofReal (source p)) volume ≤
        ENNReal.ofReal (Λ^4) * (eLpNorm f (ENNReal.ofReal (source p)) (volumeMeasure hg) +
          ENNReal.ofReal √3 * eLpNorm B (ENNReal.ofReal p) (volumeMeasure hg)) := by
  have hl := zero_lt_one.trans_le hΛ
  have hq : 1 ≤ ENNReal.ofReal (source p) := ENNReal.one_le_ofReal.mpr (source_range hp).1.le
  let k := fun x => f x - σ * traceTerm F hg B x
  have ht := traceTerm_measurable F hg hB.1
  have hkm : AEStronglyMeasurable k (volumeMeasure hg) := hf.1.sub (ht.const_mul σ)
  have hσt : eLpNorm (fun x => σ * traceTerm F hg B x) (ENNReal.ofReal (source p))
      (volumeMeasure hg) ≤ ENNReal.ofReal √3 * eLpNorm B (ENNReal.ofReal p) (volumeMeasure hg) := by
    rcases hσ with rfl | rfl
    · simp only [zero_mul]
      rw [eLpNorm_zero']
      exact zero_le
    · simp only [one_mul]
      refine (traceTerm_norm F hg hp hB.1).trans (mul_le_mul_left ?_ _)
      exact mul_le_of_le_one_right' (hA rfl)
  have hk : eLpNorm k (ENNReal.ofReal (source p)) (volumeMeasure hg) ≤
      eLpNorm f (ENNReal.ofReal (source p)) (volumeMeasure hg) +
        ENNReal.ofReal √3 * eLpNorm B (ENNReal.ofReal p) (volumeMeasure hg) :=
    (eLpNorm_sub_le hf.1 (ht.const_mul σ) hq).trans (add_le_add_right hσt _)
  have hm : AEStronglyMeasurable (scalarSource z F hg σ f B) volume :=
    (MetricWeights.weight_continuous (GlobalChart.riemannian z hg)).aestronglyMeasurable.mul
      ((measurable_iff z hg hΛ hc).mp hkm)
  have h₁ : eLpNorm (scalarSource z F hg σ f B) (ENNReal.ofReal (source p)) volume ≤
      ENNReal.ofReal (Λ^2) * eLpNorm (k ∘ z.symm) (ENNReal.ofReal (source p)) volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun y => by
      have hw := weight_le z hg hΛ hc y
      change ‖weight (metric g z) y * k (z.symm y)‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg hw.1]
      exact mul_le_mul_of_nonneg_right hw.2 (norm_nonneg _)) _
  have h₂ := h₁.trans (mul_le_mul_right ((scalar_norms z hg hΛ hc k hq).1.trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (rpow_le_square hΛ)) hk)) _)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← pow_add] at h₂
  exact ⟨⟨hm,h₂.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
    ⟨hf.2,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.2⟩))⟩,h₂⟩

/-- The bound of both sources with one constant for all exponents. -/
theorem sources_bound (hσ : σ = 0 ∨ σ = 1)
    (hA : σ = 1 → eLpNorm (F.rotationSize hg) 3 (volumeMeasure hg) ≤ 1) (hp : 3/2 < p)
    (hf : MemLp f (ENNReal.ofReal (source p)) (volumeMeasure hg))
    (hB : MemLp B (ENNReal.ofReal p) (volumeMeasure hg)) :
    eLpNorm (scalarSource z F hg σ f B) (ENNReal.ofReal (source p)) volume +
      eLpNorm (fieldSource z F B) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (sourceCost Λ) *
          (eLpNorm f (ENNReal.ofReal (source p)) (volumeMeasure hg) +
            eLpNorm B (ENNReal.ofReal p) (volumeMeasure hg)) := by
  have h₁ := (scalarSource_mem z F hg hΛ hc hσ hA hp hf hB).2
  have h₂ := (fieldSource_mem z F hg hΛ hc (by linarith) hB).2
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mul_add,sourceCost,mul_comm (3:ℝ),ENNReal.ofReal_mul (by positivity),mul_assoc]
  refine mul_le_mul_right ?_ _
  have h₃ : ENNReal.ofReal √3 + 1 ≤ ENNReal.ofReal 3 := by
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (Real.sqrt_nonneg _) zero_le_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Real.sqrt_le_sqrt (show (3:ℝ) ≤ 4 by norm_num)
    rw [show √4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq zero_le_two] at this
    linarith
  have h₄ : (1:ℝ≥0∞) ≤ ENNReal.ofReal 3 := ENNReal.one_le_ofReal.mpr (by norm_num)
  calc _ = eLpNorm f (ENNReal.ofReal (source p)) (volumeMeasure hg) +
        (ENNReal.ofReal √3 + 1) * eLpNorm B (ENNReal.ofReal p) (volumeMeasure hg) := by
        rw [add_mul,one_mul,add_assoc]
    _ ≤ ENNReal.ofReal 3 * eLpNorm f (ENNReal.ofReal (source p)) (volumeMeasure hg) +
        ENNReal.ofReal 3 * eLpNorm B (ENNReal.ofReal p) (volumeMeasure hg) :=
        add_le_add (le_mul_of_one_le_left' h₄) (mul_le_mul_left h₃ _)
    _ = _ := (mul_add _ _ _).symm

end Fields

end Curvature.LeafInverse
