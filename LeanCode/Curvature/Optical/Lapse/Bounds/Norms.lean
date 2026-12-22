import Curvature.Sequence.Holder
import Curvature.ReferenceLapse.Low.Leaf

/-!
# Products, interpolation and time norms

For `st:fd109-1:lapse-spatial` and `st:fd109-1:lapse-mixed`. The exponent identities of the Hölder
bounds on a leaf, a common bound at an intermediate exponent, and the second norm in time over an
interval of length at most one.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse

section Norms
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {a b c : Y → ℝ} {p q r : ℝ≥0∞}

theorem eLpNorm_mul (he : p⁻¹ + q⁻¹ = r⁻¹) (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) :
    eLpNorm (fun x => a x * b x) r μ ≤ eLpNorm a p μ * eLpNorm b q μ := by
  haveI : ENNReal.HolderTriple p q r := ⟨he⟩
  have h : eLpNorm (a • b) r μ ≤ eLpNorm a p μ * eLpNorm b q μ := eLpNorm_smul_le_mul_eLpNorm hb ha
  exact h

/-- The product bound with real sizes. -/
theorem eLpNorm_mul_le {A D : ℝ} (he : p⁻¹ + q⁻¹ = r⁻¹) (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (hA₀ : 0 ≤ A) (hA : eLpNorm a p μ ≤ ENNReal.ofReal A)
    (hD : eLpNorm b q μ ≤ ENNReal.ofReal D) :
    eLpNorm (fun x => a x * b x) r μ ≤ ENNReal.ofReal (A*D) := by
  rw [ENNReal.ofReal_mul hA₀]
  exact (eLpNorm_mul he ha hb).trans (mul_le_mul' hA hD)

theorem eLpNorm_le_add (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hp : 1 ≤ p) (h : ∀ x, |c x| ≤ a x + b x) :
    eLpNorm c p μ ≤ eLpNorm a p μ + eLpNorm b p μ := by
  have h₁ : eLpNorm c p μ ≤ eLpNorm (a + b) p μ :=
    eLpNorm_mono fun x => (h x).trans (le_abs_self (a x + b x))
  exact h₁.trans (eLpNorm_add_le ha hb hp)

/-- A common bound of two norms holds at each exponent between them. -/
theorem eLpNorm_interpolate (ha : Measurable a) {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)
    (he : ENNReal.ofReal (1-θ) / p + ENNReal.ofReal θ / q = r⁻¹) {A : ℝ≥0∞}
    (hp : eLpNorm a p μ ≤ A) (hq : eLpNorm a q μ ≤ A) : eLpNorm a r μ ≤ A := by
  refine (Sequence.interpolation (μ := μ) ha.norm hθ he).trans
    ((mul_le_mul' (ENNReal.rpow_le_rpow hp (sub_nonneg.mpr hθ.2))
      (ENNReal.rpow_le_rpow hq hθ.1)).trans_eq ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hθ.2) hθ.1,sub_add_cancel,ENNReal.rpow_one]

end Norms

section Exponents

/-- An identity between reciprocals of positive real exponents. -/
theorem inv_add_of_real {x y w : ℝ} (hx : 0 < x) (hy : 0 < y) (hw : 0 < w)
    (h : x⁻¹ + y⁻¹ = w⁻¹) :
    (ENNReal.ofReal x)⁻¹ + (ENNReal.ofReal y)⁻¹ = (ENNReal.ofReal w)⁻¹ := by
  rw [← ENNReal.ofReal_inv_of_pos hx,← ENNReal.ofReal_inv_of_pos hy,← ENNReal.ofReal_inv_of_pos hw,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hx.le) (inv_nonneg.mpr hy.le),h]

theorem ofReal_fraction (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ENNReal.ofReal (OfNat.ofNat m / OfNat.ofNat n) = OfNat.ofNat m / OfNat.ofNat n := by
  have hn : (0:ℝ) < OfNat.ofNat n := Nat.ofNat_pos
  rw [ENNReal.ofReal_div_of_pos hn,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]

theorem inv_three_halves : (3/2:ℝ≥0∞)⁻¹ = 2/3 := ENNReal.inv_div (by simp) (by simp)

theorem one_le_three_halves : (1:ℝ≥0∞) ≤ 3/2 := by
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  norm_num

theorem holder_six_six : (6:ℝ≥0∞)⁻¹ + 6⁻¹ = 3⁻¹ := by
  have h := inv_add_of_real (x := 6) (y := 6) (w := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rwa [ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat] at h

theorem holder_two_six : (2:ℝ≥0∞)⁻¹ + 6⁻¹ = (3/2)⁻¹ := by
  have h := inv_add_of_real (x := 2) (y := 6) (w := 3/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rwa [ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,ofReal_fraction 3 2] at h

theorem holder_three_three : (3:ℝ≥0∞)⁻¹ + 3⁻¹ = (3/2)⁻¹ := by
  have h := inv_add_of_real (x := 3) (y := 3) (w := 3/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rwa [ENNReal.ofReal_ofNat,ofReal_fraction 3 2] at h

/-- The exponents `1/4 + 5/84 = 13/42`. -/
theorem holder_four : (4:ℝ≥0∞)⁻¹ + (84/5)⁻¹ = (42/13)⁻¹ := by
  have h := inv_add_of_real (x := 4) (y := 84/5) (w := 42/13) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rwa [ENNReal.ofReal_ofNat,ofReal_fraction 84 5,ofReal_fraction 42 13] at h

/-- The exponents `1/3 + 13/42 = 9/14`. -/
theorem holder_three : (3:ℝ≥0∞)⁻¹ + (42/13)⁻¹ = (14/9)⁻¹ := by
  have h := inv_add_of_real (x := 3) (y := 42/13) (w := 14/9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rwa [ENNReal.ofReal_ofNat,ofReal_fraction 14 9,ofReal_fraction 42 13] at h

/-- The exponents `1/2 + 1/7 = 9/14`. -/
theorem holder_two : (2:ℝ≥0∞)⁻¹ + 7⁻¹ = (14/9)⁻¹ := by
  have h := inv_add_of_real (x := 2) (y := 7) (w := 14/9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rwa [ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,ofReal_fraction 14 9] at h

/-- The exponents `1/4 + 11/28 = 9/14`. -/
theorem holder_four_two : (4:ℝ≥0∞)⁻¹ + (28/11)⁻¹ = (14/9)⁻¹ := by
  have h := inv_add_of_real (x := 4) (y := 28/11) (w := 14/9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rwa [ENNReal.ofReal_ofNat,ofReal_fraction 28 11,ofReal_fraction 14 9] at h

/-- The exponent 28/11 is between 2 and 3. -/
theorem between_two_three :
    ENNReal.ofReal (1-9/14) / 2 + ENNReal.ofReal (9/14) / 3 = (28/11:ℝ≥0∞)⁻¹ := by
  have h₂ : (2:ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
  have h₃ : (3:ℝ≥0∞) = ENNReal.ofReal 3 := (ENNReal.ofReal_ofNat 3).symm
  rw [h₂,h₃,← ofReal_fraction 28 11,← ENNReal.ofReal_div_of_pos two_pos,
    ← ENNReal.ofReal_div_of_pos three_pos,← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

end Exponents

section Time
variable {s : ℝ} {q : ℝ≥0∞}

theorem time_mass (hs : s ≤ 1) : volume.restrict (Icc 0 s) univ ≤ 1 := by
  rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
  exact ENNReal.ofReal_le_one.mpr hs

/-- A constant in time over an interval of length at most one. -/
theorem time_const (hs : s ≤ 1) (c : ℝ≥0∞) :
    eLpNorm (fun _ : ℝ => c) q (volume.restrict (Icc 0 s)) ≤ c := by
  by_cases h₀ : volume.restrict (Icc 0 s) = 0
  · rw [h₀,eLpNorm_measure_zero]
    exact zero_le
  by_cases hq : q = 0
  · rw [hq,eLpNorm_exponent_zero]
    exact zero_le
  rw [eLpNorm_const c hq h₀,enorm_eq_self]
  exact mul_le_of_le_one_right' (ENNReal.rpow_le_one (time_mass hs) (by positivity))

variable {μ : Measure ℝ} {a b : ℝ → ℝ≥0∞}

theorem time_mono (h : ∀ᵐ t ∂μ, a t ≤ b t) : eLpNorm a q μ ≤ eLpNorm b q μ :=
  eLpNorm_mono_enorm_ae (by simpa only [enorm_eq_self] using h)

theorem time_add (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) (hq : 1 ≤ q) :
    eLpNorm (fun t => a t + b t) q μ ≤ eLpNorm a q μ + eLpNorm b q μ :=
  eLpNorm_add_le ha.aestronglyMeasurable hb.aestronglyMeasurable hq

theorem time_mul (c : ℝ) : eLpNorm (fun t => ENNReal.ofReal c * a t) q μ ≤
    ENNReal.ofReal c * eLpNorm a q μ :=
  eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := c.toNNReal) (.of_forall fun t => by
    rw [enorm_eq_self,enorm_eq_self]
    rfl) q

end Time
end Curvature.Optical.Lapse
