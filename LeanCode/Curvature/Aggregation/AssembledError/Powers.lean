import Curvature.Aggregation.TensorCoarea.Tensor

/-!
# Powers of the null lapse in the amplitude

For `st:active-error:assembled:coarea`. Let `β = b - 1` with `|β| ≤ κ < 1`. Suppose that the norms
of the outputs with the amplitudes `β^m a` are at most `Hκ^m` for every `m`. The identity
`b^{l+1}β^m = b^lβ^m + b^lβ^{m+1}` bounds the outputs with `bβ^m a`, and for `b⁻¹β^m a` it gives the
recursion `y_m ≤ Hκ^m + y_{m+1}`. An a priori bound `y_m ≤ Cκ^m` with any finite `C` then implies
`y_m ≤ (1-κ)⁻¹Hκ^m`. The outputs may take values in a family of fibres.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Angular (Space Sphere)
open Spectral (integrand synthesis synthesis_amplitude)

section Sequence

variable {κ H : ℝ} {C : ℝ≥0∞} {y : ℕ → ℝ≥0∞}

/-- The recursion `y_m ≤ Hκ^m + y_{m+1}` and an a priori bound `y_m ≤ Cκ^m` with a finite constant
`C` give the bound with the constant `(1-κ)⁻¹H`. -/
theorem geometric_descent (hκ : κ ∈ Ioo (0:ℝ) 1) (hH : 0 ≤ H) (hC : C ≠ ⊤)
    (h₁ : ∀ m, y m ≤ ENNReal.ofReal (H * κ ^ m) + y (m+1))
    (h₂ : ∀ m, y m ≤ C * ENNReal.ofReal (κ ^ m)) (m : ℕ) :
    y m ≤ ENNReal.ofReal ((1-κ)⁻¹ * (H * κ ^ m)) := by
  have hκ' : 0 < 1 - κ := sub_pos.mpr hκ.2
  have h (k : ℕ) : ∀ m, y m ≤
      ENNReal.ofReal ((1-κ)⁻¹ * (H * κ ^ m)) + C * ENNReal.ofReal (κ ^ (m+k)) := by
    induction k with
    | zero => exact fun m => (h₂ m).trans le_add_self
    | succ k ih =>
      intro m
      refine (h₁ m).trans ((add_le_add le_rfl (ih (m+1))).trans_eq ?_)
      have h₃ : 0 ≤ H * κ ^ m := mul_nonneg hH (pow_nonneg hκ.1.le m)
      have h₄ : 0 ≤ (1-κ)⁻¹ * (H * κ ^ (m+1)) :=
        mul_nonneg (inv_nonneg.mpr hκ'.le) (mul_nonneg hH (pow_nonneg hκ.1.le _))
      rw [← add_assoc,← ENNReal.ofReal_add h₃ h₄,add_right_comm m 1 k,add_assoc m k 1]
      congr 2
      rw [pow_succ]
      field_simp
      ring
  have h₃ : Tendsto (fun k : ℕ => ENNReal.ofReal ((1-κ)⁻¹ * (H * κ ^ m)) +
      C * ENNReal.ofReal (κ ^ (m+k))) atTop
        (𝓝 (ENNReal.ofReal ((1-κ)⁻¹ * (H * κ ^ m)) + C * ENNReal.ofReal 0)) := by
    refine tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ?_ (Or.inr hC))
    refine ENNReal.tendsto_ofReal ?_
    have h₄ := (tendsto_pow_atTop_nhds_zero_of_lt_one hκ.1.le hκ.2).const_mul (κ ^ m)
    rw [mul_zero] at h₄
    exact h₄.congr fun k => (pow_add κ m k).symm
  rw [ENNReal.ofReal_zero,mul_zero,add_zero] at h₃
  exact ge_of_tendsto' h₃ fun k => h k m

end Sequence

section Family

variable {Y : Type*} {V : Y → Type*} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    {φ b : Y → Sphere → ℝ} {a : ∀ y, Sphere → V y} {h : Space → ℂ} {l : ℤ} {m : ℕ} {y : Y}

/-- The amplitude `b^l β^m a` with `β = b - 1` and `β⁰ = 1`. -/
def lapsePower (b : Y → Sphere → ℝ) (l : ℤ) (m : ℕ) (a : ∀ y, Sphere → V y) (y : Y)
    (θ : Sphere) : V y := ((b y θ ^ l * (b y θ - 1) ^ m : ℝ) : ℂ) • a y θ

/-- For `l = m = 0` the amplitude is unchanged, also at the zeros of `β`. -/
theorem lapsePower_zero : lapsePower b 0 0 a = a := by
  funext y θ
  rw [lapsePower,zpow_zero,pow_zero,one_mul,Complex.ofReal_one,one_smul]

theorem lapsePower_enorm (y : Y) (θ : Sphere) : ‖lapsePower b l m a y θ‖ₑ =
    ‖b y θ ^ l * (b y θ - 1) ^ m‖ₑ * ‖a y θ‖ₑ := by
  rw [lapsePower,enorm_smul]
  congr 1
  rw [← ofReal_norm,← ofReal_norm,Complex.norm_real]

/-- `b^{l+1}β^m a = b^lβ^m a + b^lβ^{m+1}a`. -/
theorem lapsePower_succ (hb : ∀ θ, b y θ ≠ 0) (l : ℤ) (m : ℕ) :
    lapsePower b (l+1) m a y = fun θ => (1:ℂ) • lapsePower b l m a y θ +
      (1:ℂ) • lapsePower b l (m+1) a y θ := by
  funext θ
  rw [one_smul,one_smul,lapsePower,lapsePower,lapsePower,← add_smul,← Complex.ofReal_add]
  congr 2
  rw [zpow_add_one₀ (hb θ),pow_succ]
  ring

theorem synthesis_succ (hb : ∀ θ, b y θ ≠ 0)
    (hi : ∀ m, Integrable (integrand (φ y) (lapsePower b l m a y) h) volume) (m : ℕ) :
    synthesis (φ y) (lapsePower b (l+1) m a y) h =
      synthesis (φ y) (lapsePower b l m a y) h + synthesis (φ y) (lapsePower b l (m+1) a y) h := by
  rw [lapsePower_succ hb,synthesis_amplitude (hi m) (hi (m+1)),one_smul,one_smul]

/-- On `|b-1| ≤ κ < 1` one has `|b⁻¹β^m| ≤ (1-κ)⁻¹κ^m`. -/
theorem inverse_power_le {κ s : ℝ} (hκ : κ < 1) (hs : |s-1| ≤ κ) (m : ℕ) :
    ‖s ^ (-1:ℤ) * (s-1) ^ m‖ₑ ≤ ENNReal.ofReal ((1-κ)⁻¹) * ENNReal.ofReal (κ ^ m) := by
  have hκ' : 0 < 1 - κ := sub_pos.mpr hκ
  have h₁ : 1 - κ ≤ s := by linarith [(abs_le.mp hs).1]
  rw [← ofReal_norm,← ENNReal.ofReal_mul (inv_nonneg.mpr hκ'.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_mul,zpow_neg_one,norm_inv,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (hκ'.trans_le h₁)]
  exact mul_le_mul (inv_anti₀ hκ' h₁) (pow_le_pow_left₀ (abs_nonneg _) hs m)
    (pow_nonneg (abs_nonneg _) m) (inv_nonneg.mpr hκ'.le)

variable [MeasurableSpace Y] {μ : Measure Y}

/-- The triangle inequality for nonnegative functions. -/
theorem norm_triangle {F G K : Y → ℝ} (hF : ∀ y, 0 ≤ F y) (h : ∀ y, F y ≤ G y + K y)
    (hG : AEStronglyMeasurable G μ) (hK : AEStronglyMeasurable K μ) :
    eLpNorm F 2 μ ≤ eLpNorm G 2 μ + eLpNorm K 2 μ := by
  have h₁ : ∀ y, ‖F y‖ ≤ (G + K) y := fun y => by
    rw [Real.norm_of_nonneg (hF y)]
    exact h y
  exact (eLpNorm_mono_real h₁).trans (eLpNorm_add_le hG hK one_le_two)

/-- The norm in `L²(μ)` of the output with the amplitude `b^lβ^m a`. -/
def powerNorm (μ : Measure Y) (φ b : Y → Sphere → ℝ) (a : ∀ y, Sphere → V y) (h : Space → ℂ)
    (l : ℤ) (m : ℕ) : ℝ≥0∞ := eLpNorm (fun y => ‖synthesis (φ y) (lapsePower b l m a y) h‖) 2 μ

/-- For `l = 0` the amplitude is `β^m a`. -/
theorem powerNorm_zero (m : ℕ) : powerNorm μ φ b a h 0 m = eLpNorm (fun y =>
    ‖synthesis (φ y) (fun θ => (((b y θ - 1) ^ m : ℝ) : ℂ) • a y θ) h‖) 2 μ := by
  have h₁ : lapsePower b 0 m a = fun y θ => (((b y θ - 1) ^ m : ℝ) : ℂ) • a y θ := by
    funext y θ
    rw [lapsePower,zpow_zero,one_mul]
  rw [powerNorm,h₁]

/-- The triangle inequality for `b^{l+1}β^m a = b^lβ^m a + b^lβ^{m+1}a`. -/
theorem powerNorm_succ (hb : ∀ y θ, b y θ ≠ 0)
    (hi : ∀ m y, Integrable (integrand (φ y) (lapsePower b l m a y) h) volume)
    (hm : ∀ m, AEStronglyMeasurable (fun y => ‖synthesis (φ y) (lapsePower b l m a y) h‖) μ)
    (m : ℕ) : powerNorm μ φ b a h (l+1) m ≤
      powerNorm μ φ b a h l m + powerNorm μ φ b a h l (m+1) :=
  norm_triangle (fun _ => norm_nonneg _) (fun y => by
    rw [synthesis_succ (hb y) (fun m => hi m y) m]
    exact norm_add_le _ _) (hm m) (hm (m+1))

/-- The recursion for the inverse of the null lapse. -/
theorem powerNorm_descent (hb : ∀ y θ, b y θ ≠ 0)
    (hi : ∀ m y, Integrable (integrand (φ y) (lapsePower b l m a y) h) volume)
    (hm : ∀ l m, AEStronglyMeasurable (fun y => ‖synthesis (φ y) (lapsePower b l m a y) h‖) μ)
    (m : ℕ) : powerNorm μ φ b a h l m ≤
      powerNorm μ φ b a h (l+1) m + powerNorm μ φ b a h l (m+1) :=
  norm_triangle (fun _ => norm_nonneg _) (fun y => by
    rw [synthesis_succ (hb y) (fun m => hi m y) m]
    exact norm_le_add_norm_add _ _) (hm (l+1) m) (hm l (m+1))

/-- The powers `l ∈ {-1,0,1}` of the null lapse cost the factor `(1-κ)⁻¹`. The finite constant `C`
does not enter the bound. -/
theorem lapse_powers {κ H : ℝ} {C : ℝ≥0∞} (hκ : κ ∈ Ioo (0:ℝ) 1) (hb : ∀ y θ, b y θ ≠ 0)
    (hi : ∀ l m y, Integrable (integrand (φ y) (lapsePower b l m a y) h) volume)
    (hm : ∀ l m, AEStronglyMeasurable (fun y => ‖synthesis (φ y) (lapsePower b l m a y) h‖) μ)
    (hC : C ≠ ⊤) (hc : ∀ m, powerNorm μ φ b a h (-1) m ≤ C * ENNReal.ofReal (κ ^ m))
    (hH : 0 ≤ H) (h₀ : ∀ m, powerNorm μ φ b a h 0 m ≤ ENNReal.ofReal (H * κ ^ m))
    (m : ℕ) {l : ℤ} (hl : l ∈ ({-1,0,1} : Set ℤ)) :
    powerNorm μ φ b a h l m ≤ ENNReal.ofReal ((1-κ)⁻¹ * (H * κ ^ m)) := by
  have hκ' : 0 < 1 - κ := sub_pos.mpr hκ.2
  have h₁ : 1 ≤ (1-κ)⁻¹ := (one_le_inv₀ hκ').mpr (by linarith [hκ.1])
  have hH' (m : ℕ) : 0 ≤ H * κ ^ m := mul_nonneg hH (pow_nonneg hκ.1.le m)
  simp only [mem_insert_iff,mem_singleton_iff] at hl
  obtain hl | hl | hl := hl
  · rw [hl]
    refine geometric_descent hκ hH hC (fun m => ?_) hc m
    have h₂ := powerNorm_descent (l := -1) hb (hi (-1)) hm m
    rw [show (-1:ℤ) + 1 = 0 by norm_num] at h₂
    exact h₂.trans (add_le_add (h₀ m) le_rfl)
  · rw [hl]
    exact (h₀ m).trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (hH' m) h₁))
  · rw [hl]
    have h₂ := powerNorm_succ (l := 0) hb (hi 0) (hm 0) m
    rw [zero_add] at h₂
    refine h₂.trans ((add_le_add (h₀ m) (h₀ (m+1))).trans ?_)
    rw [← ENNReal.ofReal_add (hH' m) (hH' (m+1))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₃ : 1 + κ ≤ (1-κ)⁻¹ := by
      rw [← one_div,le_div_iff₀ hκ']
      nlinarith [sq_nonneg κ]
    calc H * κ ^ m + H * κ ^ (m+1) = (1+κ) * (H * κ ^ m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (hH' m)

end Family

end Curvature.Aggregation.AssembledError
