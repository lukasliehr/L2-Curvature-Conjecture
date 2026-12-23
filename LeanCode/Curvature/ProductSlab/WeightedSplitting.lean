import Curvature.Connection.Equations.First
import Curvature.ProductSlab.Commutator
import Curvature.ProductSlab.Completion
import Curvature.ProductSlab.HessianBounds
import Curvature.ProductSlab.MeasureBounds

/-!
# Weighted splitting and the forcing class

Lemma `st:fd156-1:weighted-splitting`. The wave operator splits as `F = -T²φ + Δφ + a·dφ`, so
the product `a T²φ` is bounded by the slice Hessian, by `|a|²|dφ|` and by `|a||F|`. The forcing
is compact and smooth on every slice, hence it represents its class in the gradient completion.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    (C : Connection.Setting I g t) {f : M → ℝ} (p : M)

/-- The trace of the slice Hessian. -/
theorem lap_le : |C.lap f p| ≤ √3 * hessLen C f p := by
  have h := dot_le (fun _ : Fin 3 => (1:ℝ)) fun i => C.spatialHessian f i i p
  have h₁ : √(∑ i, C.spatialHessian f i i p ^ 2) ≤ hessLen C f p :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => Finset.single_le_sum
      (f := fun j => C.spatialHessian f i j p ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have h₂ : √(∑ _ : Fin 3, (1:ℝ) ^ 2) = √3 := by norm_num
  simp only [one_mul,h₂] at h
  exact h.trans (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _))

/-- The pointwise splitting bound. -/
theorem lapseSecond_le (hf : SmoothScalar I f) : lapseSecond C f p ≤
    lapseLen C p * (√3 * hessLen C f p) + lapseLen C p * (lapseLen C p * gradLen C f p) +
      lapseLen C p * |C.box f p| := by
  have h := C.wave_splitting hf p
  have h₁ : C.T (C.T f) p = C.lap f p + C.dotA f p - C.box f p := by linarith
  have h₂ : |C.dotA f p| ≤ lapseLen C p * gradLen C f p := dot_le _ _
  have h₃ : |C.T (C.T f) p| ≤ √3 * hessLen C f p + lapseLen C p * gradLen C f p + |C.box f p| := by
    rw [h₁]
    exact (abs_sub _ _).trans (add_le_add_left ((abs_add_le _ _).trans
      (add_le_add (lap_le C p) h₂)) _)
  refine (mul_le_mul_of_nonneg_left h₃ (show 0 ≤ lapseLen C p from
    Real.sqrt_nonneg _)).trans_eq ?_
  ring

end Pointwise

namespace Framed

variable {S : ℝ} (D : Framed S) (W : Window S)

/-- The forcing norm `B_F = ∫_I ‖dF(t)‖₂ dt` with the slice measures. -/
def BF {𝕜 : Type*} [RCLike 𝕜] (φ : W.J × Space → 𝕜) : ℝ≥0∞ :=
  D.mixed W 1 2 (herm (fun f => gradLen (D.setting W) ((D.setting W).box f)) φ)

variable {D W} {b K : ℝ} {f : W.J × Space → ℝ}

theorem norm_const_mul {c : ℝ} (hc : 0 ≤ c) (p : ℝ≥0∞) (u : W.J × Space → ℝ) (t : W.J) :
    D.norm W p (fun q => c * u q) t = ENNReal.ofReal c * D.norm W p u t :=
  (eLpNorm_const_smul c _ _ _).trans (congrArg (· * _) (Real.enorm_of_nonneg hc))

/-- The slice bound of the weighted second time derivative. -/
theorem weighted_slice (hS : D.Sobolev W K) (hc : D.Coefficients W b) (hK : 1 ≤ K)
    (hb : K * b ≤ 1/2) (hf : Test A f) (t : W.J) :
    D.norm W 2 (lapseSecond (D.setting W) f) t ≤
      ENNReal.ofReal (4 * b) * D.norm W 2 (secondLen (D.setting W) f) t + ENNReal.ofReal (b * K) *
        D.norm W 2 (gradLen (D.setting W) ((D.setting W).box f)) t := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hb₀ := hc.nonneg
  have ca := lapseLen_continuous (D.setting W)
  have cg := gradLen_continuous (D.setting W) hf.smooth
  have ch := hessLen_continuous (D.setting W) hf.smooth
  have cF := scalar_continuous (Atoms.smooth_box (D.setting W) hf.smooth)
  have ha (q) : 0 ≤ lapseLen (D.setting W) q := Real.sqrt_nonneg _
  obtain ⟨h₁,-,-,h₆⟩ := hessian_bounds hf.smooth (test_slice hf t) hS hc hb
  have hF : D.norm W 6 ((D.setting W).box f) t ≤ ENNReal.ofReal K *
      D.norm W 2 (gradLen (D.setting W) ((D.setting W).box f)) t :=
    hS.scalar_slice (Atoms.smooth_box (D.setting W) hf.smooth)
      (slice_support (Atoms.box_support (D.setting W) hf).2 t)
  have ha₃ := (hc.slices.1 t).2.2.2.2.2.2.2.1
  have e₁ : D.norm W 2 (fun q => √3 * b * hessLen (D.setting W) f q) t ≤
      ENNReal.ofReal (2 * √3 * b) * D.norm W 2 (secondLen (D.setting W) f) t := by
    rw [norm_const_mul (by positivity)]
    refine (mul_le_mul_right h₁ _).trans_eq ?_
    rw [mul_assoc 2,ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
    ring
  have e₂ : D.norm W 2 (fun q => b * (lapseLen (D.setting W) q * gradLen (D.setting W) f q)) t ≤
      ENNReal.ofReal (b * (b * K)) * D.norm W 2 (secondLen (D.setting W) f) t := by
    rw [norm_const_mul hb₀]
    refine (mul_le_mul_right ((slice_product ca cg inverse_three_six t).trans
      (mul_le_mul' ha₃ h₆)) _).trans_eq ?_
    rw [ENNReal.ofReal_mul hb₀,ENNReal.ofReal_mul hb₀]
    ring
  have e₃ : D.norm W 2 (fun q => lapseLen (D.setting W) q * |(D.setting W).box f q|) t ≤
      ENNReal.ofReal (b * K) * D.norm W 2 (gradLen (D.setting W) ((D.setting W).box f)) t := by
    refine (slice_product ca cF.abs inverse_three_six t).trans ((mul_le_mul' ha₃
      ((eLpNorm_norm _).trans_le hF)).trans_eq ?_)
    rw [ENNReal.ofReal_mul hb₀,mul_assoc]
  have h₄ (q) : lapseSecond (D.setting W) f q ≤ (√3 * b * hessLen (D.setting W) f q +
      b * (lapseLen (D.setting W) q * gradLen (D.setting W) f q)) +
        lapseLen (D.setting W) q * |(D.setting W).box f q| := by
    have hq := hc.slices.2 q
    refine (lapseSecond_le (D.setting W) q hf.smooth).trans (add_le_add_left (add_le_add ?_ ?_) _)
    · refine (mul_le_mul_of_nonneg_right hq (by unfold hessLen; positivity)).trans_eq ?_
      ring
    · exact mul_le_mul_of_nonneg_right hq (mul_nonneg (ha q) (gradLen_nonneg _ _ _))
  have h₅ (q) : 0 ≤ lapseSecond (D.setting W) f q := mul_nonneg (ha q) (abs_nonneg _)
  refine (slice_add one_le_two ((ch.const_mul _).add ((ca.mul cg).const_mul b)) (ca.mul cF.abs)
    h₅ h₄ t).trans (add_le_add ?_ e₃)
  refine (slice_add one_le_two (ch.const_mul _) ((ca.mul cg).const_mul b) (fun q => ?_)
    (fun q => le_rfl) t).trans ((add_le_add e₁ e₂).trans ?_)
  · exact add_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (mul_nonneg hb₀ (mul_nonneg (ha q) (gradLen_nonneg _ _ _)))
  · rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h₃ : √3 ≤ 7/4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    nlinarith [mul_le_mul_of_nonneg_left hb hb₀]

/-- The forcing of a real test on a slice, a compact smooth function. -/
def forcing (hf : Test A f) (t : W.J) : Sobolev.Homogeneous.Test ℝ :=
  ⟨fun x => (D.setting W).box f (t,x),
    slice_contDiff (Atoms.smooth_box (D.setting W) hf.smooth) t,
    slice_support (Atoms.box_support (D.setting W) hf).2 t,subset_univ _⟩

/-- The forcing represents its class in the real gradient completion on every slice. -/
theorem forcing_class (hS : D.Sobolev W K) (hf : Test A f) (t : W.J) :
    ((testElement ℝ (D.forcing hf t)).value : Space → ℝ) =ᵐ[volume]
        (fun x => (D.setting W).box f (t,x)) ∧
      valueSize (D.form W t) (testElement ℝ (D.forcing hf t)) =
        D.norm W 6 ((D.setting W).box f) t ∧
      gradientSize (D.form W t) (testElement ℝ (D.forcing hf t)) =
        D.norm W 2 (gradLen (D.setting W) ((D.setting W).box f)) t ∧
      D.norm W 6 ((D.setting W).box f) t ≤ ENNReal.ofReal K *
        D.norm W 2 (gradLen (D.setting W) ((D.setting W).box f)) t := by
  have hF := Atoms.smooth_box (D.setting W) hf.smooth
  obtain ⟨h₁,h₂⟩ := testElement_sizes (𝕜 := ℝ) (G := D.form W t) (D.forcing hf t)
  refine ⟨testElement_value ℝ _,h₁.trans ?_,h₂.trans ?_,
    hS.scalar_slice hF (slice_support (Atoms.box_support (D.setting W) hf).2 t)⟩
  · rw [D.volume_form W t]
    rfl
  · rw [D.volume_form W t]
    exact congrArg (fun F => eLpNorm F 2 _) (funext fun x => (D.gradLen_slice W hF t x).symm)

/-- **Lemma** `st:fd156-1:weighted-splitting`, the two space-time bounds. -/
theorem weighted_splitting {D : Data S} (hS : D.Sobolev W K) (hc : D.Coefficients W b)
    (hK : 1 ≤ K) (hn : ∀ q, D.n W q ∈ Icc (1/2 : ℝ) 1) (hb : K * b ≤ 1/2) (hf : Test A f) :
    D.mixed W 1 2 (lapseSecond (D.setting W) f) ≤
        ENNReal.ofReal (4 * b) * D.Y W f + ENNReal.ofReal (b * K) * D.BF W f ∧
      D.total W 2 (lapseSecond (D.setting W) f) ≤
        ENNReal.ofReal (4 * b) * D.Y W f + ENNReal.ofReal (√2 * b * K) * D.JF W f := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hb₀ := hc.nonneg
  have cL := lapseSecond_continuous (D.setting W) hf.smooth
  have cG := gradLen_continuous (D.setting W) (Atoms.smooth_box (D.setting W) hf.smooth)
  have hm := (D.slice_sup W cG one_le_two).1
  have h (t : W.J) : D.norm W 2 (lapseSecond (D.setting W) f) t ≤
      ENNReal.ofReal (4 * b) * D.Y W f + D.norm W 2 (gradLen (D.setting W)
        ((D.setting W).box f)) t * ENNReal.ofReal (b * K) :=
    (weighted_slice hS hc hK hb hf t).trans (add_le_add
      (mul_le_mul_right (le_self_add.trans (Data.slices_le_Y f t)) _) (mul_comm _ _).le)
  have h₁ {P : ℝ≥0∞} (hP : 1 ≤ P) (hP' : P ≠ ⊤) : D.mixed W P 2 (lapseSecond (D.setting W) f) ≤
      ENNReal.ofReal (4 * b) * D.Y W f + ENNReal.ofReal (b * K) *
        D.mixed W P 2 (gradLen (D.setting W) ((D.setting W).box f)) := by
    refine (timeNorm_mono h).trans ((timeNorm_add measurable_const
      (hm.mul_const _) hP).trans (add_le_add (timeNorm_le D.le_one fun t => le_rfl) ?_))
    rw [timeNorm_mul hm (zero_lt_one.trans_le hP).ne' hP',mul_comm]
    exact le_rfl
  constructor
  · rw [BF,herm_gradBox_real]
    exact h₁ le_rfl ENNReal.one_ne_top
  · refine (D.measure_bounds W (cL.measurable.enorm) hn).1.trans
      ((h₁ one_le_two ENNReal.ofNat_ne_top).trans (add_le_add_right ?_ _))
    have he : ENNReal.ofReal (√2 * b * K) = ENNReal.ofReal (b * K) * ENNReal.ofReal √2 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [JF,herm_gradBox_real,he,mul_assoc]
    exact mul_le_mul_right (D.measure_bounds W (cG.measurable.enorm) hn).2.1 _

end Framed
end Curvature.ProductSlab
