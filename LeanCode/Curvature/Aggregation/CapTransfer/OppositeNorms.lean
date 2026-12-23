import Curvature.Aggregation.CapInputs.Norms
import Curvature.Aggregation.CapTransfer.OppositeSplit

/-!
# The norms of the opposing caps

Step 2 of Lemma `st:fd139-1:test-transport`. For a Borel majorant `B` with own second norm at most
`N` on the second cap, the absolute caps `P` of `B` and `Q` of `MB` satisfy
`‖P‖₂ ≤ 64 (Kc)^k γ' √Λ N` and `‖Q‖_{3/2} ≤ 64 (Kc)^k γ' √Λ N g`, where `g` bounds `M_ω` in `L⁶`.
The last part is Hölder's inequality at `(2,2)` and `(3,3/2)` for the products of the first and the
second cap.
-/

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.CapTransfer

open Angular (Space Sphere σ)
open CapInputs.Background (holder_nonnegative)
open Optical.AngularGeometry Optical.PhaseSlab
open TransportCap (Cap SliceFrame Transport exists_frame)

variable {S K : ℝ} {G : Transport S K} (c : Cap G) {M B : ℝ × Space → Sphere → ℝ} {a : ℤ}

/-- The bound of `Q`, the mixed estimate of the coarea lemma for real symbols. -/
theorem mixed_real (hB : c.Symbol B) (hM : c.Symbol M) (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ)
    {N g : ℝ≥0∞} (h₂ : c.own 2 B ≤ N) (h₆ : ∀ θ ∈ c.cap, eLpNorm (fun p => M p θ) 6 G.V ≤ g) :
    eLpNorm (c.absolute a k fun p θ => M p θ * B p θ) (3 / 2) G.V ≤
      ENNReal.ofReal (64 * (c.base k * √c.Λ)) * (N * g) := by
  obtain ⟨e⟩ := exists_frame G.slab
  have h := (c.capData.faces e).mixed_bound (k := k) ha (hB.complex e) (hM.complex e)
  have h1 : TransportCap.own c.capData.face (c.capData.operator e).cap 2
      (fun p θ => (B p θ : ℂ)) = c.own 2 B := c.own_complex B
  have h2 : (fun (p : ℝ × Space) (θ : Sphere) => (M p θ : ℂ) • (B p θ : ℂ)) =
      fun p θ => ((M p θ * B p θ : ℝ) : ℂ) := by
    funext p θ
    exact (Complex.ofReal_mul _ _).symm
  rw [h1,h2] at h
  rw [c.absolute_norm e]
  refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul' h₂
    (essSup_le_of_ae_le _ ?_)))
  · change 64 * c.c * (K * c.c) ^ k * √c.Λ * c.γ ≤ _
    have h3 : 0 ≤ c.base k * √c.Λ := mul_nonneg (c.base_nonneg k) (Real.sqrt_nonneg _)
    have h4 : 64 * c.c * (K * c.c) ^ k * √c.Λ * c.γ = 64 * (c.c * (c.base k * √c.Λ)) := by
      rw [Cap.base]
      ring
    rw [h4]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h3 c.le_one) (by norm_num)
  · filter_upwards [ae_restrict_mem c.cap_measurable] with θ hθ
    refine (eLpNorm_congr_norm_ae (.of_forall fun p => ?_)).trans_le (h₆ θ hθ)
    exact Complex.norm_real _

/-- The bound of `P`, the first estimate of the coarea lemma at the exponent two. -/
theorem second_real (hB : c.Symbol B) (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ) {N : ℝ≥0∞}
    (h₂ : c.own 2 B ≤ N) :
    eLpNorm (c.absolute a k B) 2 G.V ≤ ENNReal.ofReal (64 * (c.base k * √c.Λ)) * N := by
  refine (c.own_bound hB ha k le_rfl ENNReal.ofNat_ne_top).trans (mul_le_mul' ?_ h₂)
  rw [ENNReal.toReal_ofNat,show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num,← Real.sqrt_eq_rpow]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [Cap.base]
  ring

section Products

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {f g : Z → ℝ≥0∞}

theorem lintegral_two (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, f x * g x ∂μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have h : (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 1⁻¹ := by
    rw [ENNReal.inv_two_add_inv_two,inv_one]
  refine le_trans (le_of_eq ?_) (holder_nonnegative h hf hg)
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp only [enorm_eq_self]

theorem lintegral_three (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, f x * g x ∂μ ≤ eLpNorm f 3 μ * eLpNorm g (3 / 2) μ := by
  have h : (3:ℝ≥0∞)⁻¹ + (3 / 2)⁻¹ = 1⁻¹ := by
    have h1 : (3 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have h2 : (3 / 2 : ℝ≥0∞) ≠ 0 := (ENNReal.div_pos (by norm_num) (by norm_num)).ne'
    refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_inv,ENNReal.toReal_inv,
      ENNReal.toReal_div,ENNReal.toReal_inv,ENNReal.toReal_ofNat,ENNReal.toReal_ofNat,
      ENNReal.toReal_one]
    norm_num
  refine le_trans (le_of_eq ?_) (holder_nonnegative h hf hg)
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp only [enorm_eq_self]

/-- **The two Hölder inequalities of the opposite products.** Here `T` is the absolute cap of the
second symbol and `U` the length of the first cap, with the majorant `D (f P + g Q)` of `U T`. -/
theorem opposite_holder {U T P Q : Z → ℝ≥0∞} {D x y q r : ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hP : AEMeasurable P μ) (hQ : AEMeasurable Q μ)
    (h : ∀ᵐ z ∂μ, U z * T z ≤ D * (f z * P z + g z * Q z)) (hD : D ≠ ⊤)
    (h₁ : eLpNorm f 2 μ ≤ x) (h₂ : eLpNorm P 2 μ ≤ q) (h₃ : eLpNorm g 3 μ ≤ y)
    (h₄ : eLpNorm Q (3 / 2) μ ≤ r) : ∫⁻ z, U z * T z ∂μ ≤ D * (x * q + y * r) := by
  refine (lintegral_mono_ae h).trans ?_
  rw [lintegral_const_mul' _ _ hD,lintegral_add_left' (f := fun z => f z * P z) (hf.mul hP)]
  exact mul_le_mul_right (add_le_add ((lintegral_two hf hP).trans (mul_le_mul' h₁ h₂))
    ((lintegral_three hg hQ).trans (mul_le_mul' h₃ h₄))) _

end Products

end Curvature.Aggregation.CapTransfer
