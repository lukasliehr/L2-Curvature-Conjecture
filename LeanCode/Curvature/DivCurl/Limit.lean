import Curvature.DivCurl.CompactEstimate
import Curvature.Analysis.ExtendedNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith

/-!
# Removing the compact cutoff from the div–curl bound

Corollary 135.9, `lem:divcurl:spacetime` (part20.tex, lines 2834–2855).
Keep the error `2 d` until the limit. Lower semicontinuity of the extended
L² seminorm gives the two unweighted estimates directly. The argument
never divides by the curvature norm and also covers zero total volume.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Curvature.DivCurl

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K G R Ric : X → ℝ} {χ dχ : ℕ → X → ℝ} {ε : ℕ → ℝ}

/-- The two compact bounds imply linear bounds with a common error. -/
theorem compact_linear_bounds {x y b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hx : x ≤ Real.sqrt (d ^ 2 + 5 / 8 * b ^ 2) + d)
    (hy : y ≤ Real.sqrt (2 * (d ^ 2 + 5 / 8 * b ^ 2))) :
    x ≤ b + 2 * d ∧ y ≤ 5 / 4 * b + 2 * d := by
  constructor
  · have hs : Real.sqrt (d ^ 2 + 5 / 8 * b ^ 2) ≤ b + d :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg hb hd]⟩
    linarith
  · refine hy.trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    nlinarith [mul_nonneg hb hd]

private theorem weighted_norm_le {u ψ : X → ℝ} {c : ℝ} (hu : MemLp u 2 μ)
    (hψ : Measurable ψ) (hc : 0 ≤ c) (hb : ∀ x, |ψ x| ≤ c) :
    lpNorm (fun x => ψ x * u x) 2 μ ≤ c * lpNorm u 2 μ := by
  have he : eLpNorm (fun x => ψ x * u x) 2 μ ≤ ENNReal.ofReal c * eLpNorm u 2 μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  have ht := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c)) hu.eLpNorm_ne_top
  have hm : AEStronglyMeasurable (fun x => ψ x * u x) μ := hψ.aestronglyMeasurable.mul hu.1
  rw [← toReal_eLpNorm hm, ← toReal_eLpNorm hu.1]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] using ENNReal.toReal_mono ht he

/-- Control an unweighted seminorm by a limit of bounds on weighted
real norms. Each weighted function belongs to L². -/
private theorem remove_cutoff {f : X → ℝ} {C : ℝ} {err : ℕ → ℝ}
    (hχ : ∀ m, Measurable (χ m)) (hf : AEStronglyMeasurable f μ)
    (hlim : ∀ x, Tendsto (fun m => χ m x) atTop (𝓝 1))
    (herr : Tendsto err atTop (𝓝 0))
    (hi : ∀ m, MemLp (fun x => χ m x * f x) 2 μ)
    (hb : ∀ m, lpNorm (fun x => χ m x * f x) 2 μ ≤ C + err m) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal C := by
  let F : ℕ → X → ℝ := fun m x => χ m x * f x
  have hF (m : ℕ) : AEStronglyMeasurable (F m) μ := (hχ m).aestronglyMeasurable.mul hf
  have ht : ∀ᵐ x ∂μ, Tendsto (fun m => F m x) atTop (𝓝 (f x)) :=
    .of_forall fun x => by simpa [F] using (hlim x).mul_const (f x)
  have hC : Tendsto (fun m => ENNReal.ofReal (C + err m)) atTop (𝓝 (ENNReal.ofReal C)) :=
    ENNReal.tendsto_ofReal (by simpa using herr.const_add C)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hF f ht).trans ?_
  rw [← hC.liminf_eq]
  refine liminf_le_liminf (.of_forall fun m => ?_)
  exact (ofReal_lpNorm (hi m)).symm.trans_le (ENNReal.ofReal_le_ofReal (hb m))

/-- The two limiting bounds when curvature has finite L² norm. -/
theorem component_limits (hK : MemLp K 2 μ) (hG : Measurable G) (hR : MemLp R 2 μ)
    (hχm : ∀ m, Measurable (χ m)) (hdχm : ∀ m, Measurable (dχ m))
    (hχ : ∀ m x, χ m x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ x, Tendsto (fun m => χ m x) atTop (𝓝 1))
    (hε : ∀ m x, |dχ m x| ≤ ε m) (hεlim : Tendsto ε atTop (𝓝 0))
    (hc : ∀ m, CompactEstimate μ K G R (χ m) (dχ m)) :
    eLpNorm G 2 μ ≤ eLpNorm R 2 μ ∧
    eLpNorm (fun x => K x ^ 2) 2 μ ≤ ENNReal.ofReal (5 / 4 * lpNorm R 2 μ) := by
  let err : ℕ → ℝ := fun m => 2 * (|ε m| * lpNorm K 2 μ)
  have ht : Tendsto err atTop (𝓝 0) := by
    simpa [err] using ((hεlim.abs.mul_const (lpNorm K 2 μ)).const_mul 2)
  have hb (m : ℕ) :
      lpNorm (fun x => χ m x * G x) 2 μ ≤ lpNorm R 2 μ + err m ∧
      lpNorm (fun x => χ m x * K x ^ 2) 2 μ ≤ 5 / 4 * lpNorm R 2 μ + err m := by
    have h₁ := weighted_norm_le hR (hχm m) zero_le_one
      (fun x => by rw [abs_of_nonneg (hχ m x).1]; exact (hχ m x).2)
    have h₂ := weighted_norm_le hK (hdχm m) (abs_nonneg (ε m))
      (fun x => (hε m x).trans (le_abs_self _))
    have ht' := (hc m).bounds
    obtain ⟨hx, hy⟩ := compact_linear_bounds lpNorm_nonneg lpNorm_nonneg ht'.1 ht'.2
    unfold err
    constructor <;> linarith
  refine ⟨(remove_cutoff hχm hG.aestronglyMeasurable hχlim ht (fun m => (hc m).gradient)
    (fun m => (hb m).1)).trans_eq (ofReal_lpNorm hR), ?_⟩
  exact remove_cutoff hχm (hK.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable
    hχlim ht (fun m => (hc m).square) (fun m => (hb m).2)

private theorem ricci_norm_bound (hK : MemLp K 2 μ) (hR : MemLp R 2 μ)
    (hRic : ∀ x, |Ric x| ≤ |R x| / 2 + K x ^ 2) :
    eLpNorm Ric 2 μ ≤ ENNReal.ofReal (1 / 2 : ℝ) * eLpNorm R 2 μ +
      eLpNorm (fun x => K x ^ 2) 2 μ := by
  let f := (1 / 2 : ℝ) • (fun x => ‖R x‖)
  let g := fun x => K x ^ 2
  have hf : AEStronglyMeasurable f μ := hR.1.norm.const_smul _
  have hg : AEStronglyMeasurable g μ := (hK.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable
  have hi : eLpNorm Ric 2 μ ≤ eLpNorm (f + g) 2 μ := by
    apply eLpNorm_mono_real
    intro x
    simp only [f, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    linarith [hRic x]
  refine (hi.trans (eLpNorm_add_le hf hg (by norm_num))).trans_eq ?_
  unfold f g
  rw [eLpNorm_const_smul, eLpNorm_norm, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by norm_num)]

/-- Final scalar passage in Corollary 135.9. Curvature can have infinite
extended norm. Only the second form is assumed to belong to L². -/
theorem global_estimate (hK : MemLp K 2 μ) (hG : Measurable G) (hR : Measurable R)
    (hRic : ∀ x, |Ric x| ≤ |R x| / 2 + K x ^ 2)
    (hχm : ∀ m, Measurable (χ m)) (hdχm : ∀ m, Measurable (dχ m))
    (hχ : ∀ m x, χ m x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ x, Tendsto (fun m => χ m x) atTop (𝓝 1))
    (hε : ∀ m x, |dχ m x| ≤ ε m) (hεlim : Tendsto ε atTop (𝓝 0))
    (hc : ∀ m, CompactEstimate μ K G R (χ m) (dχ m)) :
    eLpNorm G 2 μ + eLpNorm K 4 μ ^ 2 + eLpNorm Ric 2 μ ≤ 4 * eLpNorm R 2 μ ∧
      4 * eLpNorm R 2 μ ≤ 11 * eLpNorm R 2 μ := by
  refine ⟨?_, mul_le_mul_left (by norm_num) _⟩
  by_cases h : eLpNorm R 2 μ = ∞
  · rw [h, ENNReal.mul_top (by norm_num)]
    exact le_top
  have hm : MemLp R 2 μ := ⟨hR.aestronglyMeasurable, lt_top_iff_ne_top.mpr h⟩
  obtain ⟨hg, hs⟩ := component_limits hK hG hm hχm hdχm hχ hχlim hε hεlim hc
  have hsq := Sequence.extended_norm_square μ 2 K
  norm_num at hsq
  rw [← hsq]
  refine (add_le_add (add_le_add hg hs)
    ((ricci_norm_bound hK hm hRic).trans (add_le_add le_rfl hs))).trans ?_
  rw [← ofReal_lpNorm hm, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hb : 0 ≤ lpNorm R 2 μ := lpNorm_nonneg
  rw [← ENNReal.ofReal_add hb (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Curvature.DivCurl
