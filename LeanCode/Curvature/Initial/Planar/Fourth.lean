import Curvature.Initial.Planar.Lines

/-!
# The fourth power on a plane

Lemma 47.1 (`st:PI-calculus:GN`). Transfer the product of the
two line bounds back to Euclidean volume. Cauchy–Schwarz costs one.
The argument uses no division by the lengths of the input fields.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.Planar
open Parabolic.Graph (Plane)
open Sobolev (axis)
open Sobolev.Grid (plane volume_plane)
variable {u v w Z : Plane → ℝ}

theorem square_bound (hu : Fast u) (hv : Fast v) (hs : ContDiff ℝ 1 u)
    (hn : ∀ y, 0 ≤ u y) (hb : ∀ i y, |D i u y| ≤ 2 * v y) :
    (∫ y, u y ^ 2) ≤ (∫ y, v y)^2 := by
  let l := fun x : ℝ => ∫ y, v (plane (x,y))
  let r := fun y : ℝ => ∫ x, v (plane (x,y))
  have he : MeasurableEmbedding plane := plane.toHomeomorph.measurableEmbedding
  have h : Integrable (v ∘ plane) (volume.prod volume) :=
    (volume_plane.integrable_comp_emb he).mpr hv.integrable
  have hh : Integrable (fun z : ℝ × ℝ => u (plane z)^2) (volume.prod volume) :=
    (volume_plane.integrable_comp_emb he).mpr hu.sq.integrable
  calc
    _ = ∫ z : ℝ × ℝ, u (plane z)^2 ∂volume.prod volume :=
      (volume_plane.integral_comp he (fun y => u y^2)).symm
    _ ≤ ∫ z : ℝ × ℝ, l z.1 * r z.2 ∂volume.prod volume := by
      refine integral_mono hh (h.integral_prod_left.mul_prod h.integral_prod_right) ?_
      rintro ⟨x,y⟩
      have hl := along_last hu hv hs (hb 1) x y
      have hr := along_first hu hv hs (hb 0) x y
      change u (plane (x,y)) ^ 2 ≤ l x * r y
      rw [pow_two]
      exact mul_le_mul hl hr (hn _) ((hn _).trans hl)
    _ = _ := by
      rw [integral_prod_mul l r,pow_two,← volume_plane.integral_comp he v]
      exact congrArg₂ (· * ·) (integral_prod (v ∘ plane) h).symm
        (integral_prod_symm (v ∘ plane) h).symm

theorem product_sq (hw : Fast w) (hZ : Fast Z) (hw₀ : ∀ y, 0 ≤ w y) (hZ₀ : ∀ y, 0 ≤ Z y) :
    (∫ y, w y * Z y)^2 ≤ (∫ y, w y ^ 2) * (∫ y, Z y ^ 2) := by
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) (f := w) (g := Z)
    Real.HolderConjugate.two_two (.of_forall hw₀) (.of_forall hZ₀)
    (by simpa using hw.mem) (by simpa using hZ.mem)
  simp_rw [Real.rpow_two,← Real.sqrt_eq_rpow] at hh
  have ha : 0 ≤ ∫ y, w y * Z y := integral_nonneg (fun y => mul_nonneg (hw₀ y) (hZ₀ y))
  refine (pow_le_pow_left₀ ha hh 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _)]

theorem norm_pow {n : ℕ} (hn : 1 ≤ n) (hw : ∀ y, 0 ≤ w y)
    (hi : Integrable (fun y => w y ^ n)) :
    eLpNorm w n volume ^ n = ENNReal.ofReal (∫ y, w y ^ n) := by
  have he := GraphTail.norm_power w volume (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  rw [ENNReal.ofReal_natCast,ENNReal.rpow_natCast] at he
  rw [he,ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun y => pow_nonneg (hw y) _)]
  exact lintegral_congr fun y => by
    rw [ENNReal.rpow_natCast,Real.enorm_eq_ofReal_abs,abs_of_nonneg (hw y),
      ENNReal.ofReal_pow (hw y)]

theorem fourth_power (hw : Fast w) (hZ : Fast Z)
    (hw₀ : ∀ y, 0 ≤ w y) (hZ₀ : ∀ y, 0 ≤ Z y)
    (hs : ContDiff ℝ 1 (fun y => w y ^ 2))
    (hb : ∀ i y, |D i (fun x => w x ^ 2) y| ≤ 2 * w y * Z y) :
    eLpNorm w 4 volume ^ 4 ≤ eLpNorm w 2 volume ^ 2 * eLpNorm Z 2 volume ^ 2 ∧
    eLpNorm w 2 volume ^ 2 * eLpNorm Z 2 volume ^ 2 ≤
      4 * eLpNorm w 2 volume ^ 2 * eLpNorm Z 2 volume ^ 2 := by
  constructor
  · have hs' := square_bound hw.sq (hw.mul hZ) hs (fun y => sq_nonneg _)
      (fun i y => (hb i y).trans_eq (mul_assoc ..))
    have h₄ : Integrable (fun y => w y ^ 4) := by
      simpa only [← pow_mul,show 2*2 = (4:ℕ) by decide] using hw.sq.sq.integrable
    have H := hs'.trans (product_sq hw hZ hw₀ hZ₀)
    simp only [← pow_mul,show 2*2 = (4:ℕ) by decide] at H
    have h := ENNReal.ofReal_le_ofReal H
    rw [ENNReal.ofReal_mul (integral_nonneg fun y => sq_nonneg _),
      ← norm_pow (by decide) hw₀ h₄,← norm_pow (by decide) hw₀ hw.sq.integrable,
      ← norm_pow (by decide) hZ₀ hZ.sq.integrable] at h
    simpa using h
  · rw [mul_assoc (4:ℝ≥0∞)]
    exact le_mul_of_one_le_left zero_le (by norm_num)

end Curvature.Initial.Planar
