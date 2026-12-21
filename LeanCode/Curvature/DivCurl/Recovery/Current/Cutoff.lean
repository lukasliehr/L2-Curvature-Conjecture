import Curvature.DivCurl.Recovery.Current.Integral
import Curvature.DivCurl.Exhaustion
import Curvature.Harmonic.TensorNorm
import Curvature.Geometry.BorelNorm

/-!
# Compact testing of the spatial recovery current

Step 3 of `st:a21-intrinsic-recovery:bounds`. Only the lengths of the
field, the spatial curvature and a common majorant of the two sources
are assumed square integrable globally. The next derivative is cut off
before using the current identity on the boundaryless manifold.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Topology Manifold

noncomputable section

namespace Curvature.DivCurl.Recovery.Current

open Tensor

private theorem tested_divergence (n : ℕ) {χ G f r d V : ℝ} (hc : χ ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ r) (h : G^2 ≤ V + traceCost n * d^2 + errorCost n * r * f^2) :
    (χ * G)^2 ≤ χ^2 * V + traceCost n * d^2 + errorCost n * (‖r‖ * ‖(χ * f)^2‖) := by
  rw [mul_pow,Real.norm_of_nonneg hr,Real.norm_of_nonneg (sq_nonneg _),mul_pow]
  have hc' : χ^2 ≤ 1 := pow_le_one₀ hc.1 hc.2
  have ht := mul_le_of_le_one_left (mul_nonneg (traceCost_nonneg n) (sq_nonneg d)) hc'
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg χ),ht]

variable {E M ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {g : BilinearField 𝓘(ℝ, E) M} {n : ℕ} (hg : IsRiemannian 𝓘(ℝ, E) g)
    {b : Basis ι ℝ E} (s : Fin (n+1)) {F : Field E M 0 (n+1)}

local notation "I₀" => 𝓘(ℝ,E)
local notation "dF" => covariantDerivative b hg.toSmoothMetric F

private theorem tested_current
    (χ : M → ℝ) (p : M) (e : Frame hg p) (hχ : hg.differentialNorm χ p ≤ 1) :
    -(χ p * mvfderiv I₀ χ p (vector hg b s F p)) ≤
      vectorCost n * (‖hg.tensorNorm (F p)‖ *
        ‖χ p * hg.tensorNorm (covariantDerivative b hg.toSmoothMetric F p)‖) := by
  have h := (differential_bound hg χ p (vector hg b s F p)).trans
    ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hχ).trans (vector_bound hg b s F e))
  refine (neg_le_abs _).trans ?_
  rw [abs_mul,norm_mul,Real.norm_eq_abs (χ p),Real.norm_of_nonneg
    (show 0 ≤ hg.tensorNorm (dF p) from Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq ?_
  rw [Real.norm_of_nonneg (show 0 ≤ hg.tensorNorm (F p) from Real.sqrt_nonneg _)]
  ring

variable [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] (c : OrthonormalBasis κ ℝ E)
    {d : M → ℝ} {L : ℝ}

set_option maxHeartbeats 600000 in
theorem cutoff_estimate (hdim : finrank ℝ E = 3)
    (hF : RegularOn b ∞ F univ) (hL : 0 ≤ L)
    (hf : hg.tensorLp c 2 univ F ≤ ENNReal.ofReal L)
    (hr : hg.tensorLp c 2 univ (hg.jetTensor 0) ≤ ENNReal.ofReal L)
    (hd : Measurable (α := hg.spatialSpace c) d)
    (hd₂ : eLpNorm d 2 (hg.spatialVolume c) ≤ ENNReal.ofReal L)
    (hD : ∀ p (e : Frame hg p) I, |D s e.val (dF p) I| ≤ d p)
    (hH : ∀ p (e : Frame hg p) i j I, |H s e.val (dF p) i j I| ≤ d p)
    {χ : M → ℝ} (hχ : ContMDiff I₀ 𝓘(ℝ) 1 χ) (hc : HasCompactSupport χ)
    (h₀ : ∀ x, χ x ∈ Icc (0:ℝ) 1) (h₁ : ∀ x, hg.differentialNorm χ x ≤ 1) :
    let μ := hg.spatialVolume c
    let X := (eLpNorm (χ * fun x => hg.tensorNorm (dF x)) 2 μ).toReal
    let u := (eLpNorm (χ * fun x => hg.tensorNorm (F x)) 4 μ).toReal
    X^2 ≤ cutoffCost n L * (1 + u^2 + X) := by
  let μ := hg.spatialVolume c
  let f := fun p => hg.tensorNorm (F p)
  let r := fun p => hg.tensorNorm (hg.curvatureTensor p)
  let G := fun p => hg.tensorNorm (dF p)
  have fcont : Continuous f := continuousOn_univ.mp (hg.tensorNorm_regularOn hF)
  have rcont : Continuous r :=
    continuousOn_univ.mp (hg.tensorNorm_regularOn (hg.smooth_curvatureTensor b))
  have Gcont : Continuous G := continuousOn_univ.mp (hg.tensorNorm_regularOn
    (smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hF))
  rw [IsRiemannian.tensorLp,hg.scalarLp_univ] at hf hr
  have hf₂ : MemLp (α := hg.spatialSpace c) f 2 μ :=
    ⟨(hg.spatialVolume_measurable c fcont.measurable).aestronglyMeasurable,
      hf.trans_lt ENNReal.ofReal_lt_top⟩
  have hr₂ : MemLp (α := hg.spatialSpace c) r 2 μ :=
    ⟨(hg.spatialVolume_measurable c rcont.measurable).aestronglyMeasurable,
      hr.trans_lt ENNReal.ofReal_lt_top⟩
  have hm : MemLp (α := hg.spatialSpace c) d 2 μ :=
    ⟨hd.aestronglyMeasurable, hd₂.trans_lt ENNReal.ofReal_lt_top⟩
  have hG : MemLp (α := hg.spatialSpace c) (χ * G) 2 μ :=
    weighted_memLp hg c Gcont hχ.continuous hc
  have hu : MemLp (α := hg.spatialSpace c) (fun x => (χ * f) x ^ 2) 2 μ := by
    refine compact_memLp hg c _ ((hχ.continuous.mul fcont).pow 2) ?_
    simp only [sq]
    exact (hc.mul_right (f' := f)).mul_right (f' := χ * f)
  have hV : ContMDiff I₀ (I₀).tangent 1 (T% (vector hg b s F)) :=
    (contMDiffOn_univ.mp (vector_smooth hg s hF)).of_le (by simp)
  obtain ⟨hiD,hiJ,he⟩ := square_test_parts hg c hV hχ hc
  have hb := estimate_of_parts (A := hg.spatialSpace c) (μ := μ) n
    (f := f) (G := χ * G) (r := r) (d := d) (u := χ * f) hf₂ hG hr₂ hm hu hiD hiJ he
  refine cost_bound n hL ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal hL hd₂) (ENNReal.toReal_le_of_le_ofReal hL hr)
    (ENNReal.toReal_le_of_le_ofReal hL hf) (hb ?_ ?_)
  · intro p
    obtain ⟨e⟩ := frame_nonempty hg hdim p
    exact tested_divergence n (h₀ p) (Real.sqrt_nonneg _)
      (divergence_lower hg s hF e (hD p e) (hH p e))
  · intro p
    obtain ⟨e⟩ := frame_nonempty hg hdim p
    exact tested_current hg s (b := b) (F := F) χ p e (h₁ p)

theorem cutoff_tail (hdim : finrank ℝ E = 3)
    (hF : RegularOn b ∞ F univ) (hL : 0 ≤ L)
    (hf : hg.tensorLp c 2 univ F ≤ ENNReal.ofReal L)
    (hr : hg.tensorLp c 2 univ (hg.jetTensor 0) ≤ ENNReal.ofReal L)
    (hd : Measurable (α := hg.spatialSpace c) d)
    (hd₂ : eLpNorm d 2 (hg.spatialVolume c) ≤ ENNReal.ofReal L)
    (hD : ∀ p (e : Frame hg p) I, |D s e.val (dF p) I| ≤ d p)
    (hH : ∀ p (e : Frame hg p) i j I, |H s e.val (dF p) i j I| ≤ d p)
    (seq : hg.CutoffSequence) :
    ∀ᶠ m in atTop,
      let μ := hg.spatialVolume c
      let X := (eLpNorm (seq.χ m * fun x => hg.tensorNorm (dF x)) 2 μ).toReal
      let u := (eLpNorm (seq.χ m * fun x => hg.tensorNorm (F x)) 4 μ).toReal
      X^2 ≤ cutoffCost n L * (1 + u^2 + X) := by
  filter_upwards [seq.tendsto_ε.eventually (gt_mem_nhds zero_lt_one)] with m hm
  exact cutoff_estimate hg s c hdim hF hL hf hr hd hd₂ hD hH (seq.regular m)
    (seq.compact m) (seq.bounds m) (fun x => (seq.differential_le m x).trans hm.le)

end Curvature.DivCurl.Recovery.Current
