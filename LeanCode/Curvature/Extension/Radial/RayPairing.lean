import Curvature.Extension.Radial.Ray

/-!
# Integrable ray kernels tested against compact functions

The rescaled product has compact support in the joint ray and spatial variables.
Its absolute integral after rescaling gives the joint integrability required to
interchange the two original integrals. The factor of the Jacobian is `t^3`.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Distributions

noncomputable section

namespace Curvature.Extension.Radial

variable {d : Dir} {B J : X → ℝ} {m : ℤ} {k : ℕ}

theorem compact_of_profile (hs : tsupport B ⊆ closedBall (axis d) (1 / 8)) :
    HasCompactSupport B :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs

/-- Bounded test support and separation of the profile from zero give compact
joint support, with no truncation of the ray left in the final identity. -/
theorem ray_product_compact {J : ℝ → X → ℝ} {R : ℝ}
    (hs : ∀ t z, J t z ≠ 0 → ‖z - axis d‖ ≤ 1 / 8 ∧ ‖t • z‖ ≤ R) :
    HasCompactSupport (fun p : ℝ × X => J p.1 p.2) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -(2*R)) (b := 2*R)).prod (isCompact_closedBall (axis d) (1 / 8)))
  rintro ⟨t,z⟩ h
  obtain ⟨hz, hr⟩ := hs t z h
  rw [norm_smul, Real.norm_eq_abs] at hr
  have ha := (norm_bounds hz).1
  have he : |t| ≤ 2 * R := by nlinarith [abs_nonneg t]
  exact ⟨abs_le.mp he, mem_closedBall_iff_norm.mpr hz⟩

abbrev positiveLine : Measure ℝ := volume.restrict (Ioi 0)

def rayProduct (k : ℕ) (B J : X → ℝ) (p : ℝ × X) : ℝ :=
  p.1 ^ k * B p.2 * J (p.1 • p.2)

theorem rayProduct_integrable (k : ℕ) (hs : tsupport B ⊆ closedBall (axis d) (1 / 8))
    (hB : Continuous B) (hJ : Continuous J) (hk : HasCompactSupport J) :
    Integrable (rayProduct k B J) (positiveLine.prod volume) := by
  obtain ⟨R, _, hR⟩ := Sobolev.exists_support_radius hk
  have hc : Continuous (rayProduct k B J) := by unfold rayProduct; fun_prop
  have hK : HasCompactSupport (rayProduct k B J) := by
    refine ray_product_compact (J := fun t z => t ^ k * B z * J (t • z)) (d := d) (R := R) ?_
    intro t z ht
    have hz : B z ≠ 0 := by intro H; simp [H] at ht
    have hr : J (t • z) ≠ 0 := by intro H; simp [H] at ht
    exact ⟨mem_closedBall_iff_norm.mp (hs (subset_tsupport _ hz)),
      mem_closedBall_zero_iff.mp (hR (subset_tsupport _ hr))⟩
  have H := hc.integrable_of_hasCompactSupport
    (μ := (volume : Measure ℝ).prod (volume : Measure X)) hK
  exact H.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)

def singularProduct (m : ℤ) (B J : X → ℝ) (p : ℝ × X) : ℝ :=
  p.1 ^ m * B (p.1⁻¹ • p.2) * J p.2

theorem scale_integral (B J : X → ℝ) (hm : m + 3 = k) {t : ℝ} (ht : 0 < t) :
    (∫ x, singularProduct m B J (t, x)) = ∫ z, rayProduct k B J (t, z) := by
  let G (z : X) := B z * J (t • z)
  have he (x : X) : singularProduct m B J (t, x) = t ^ m * G (t⁻¹ • x) := by
    simp only [singularProduct, G, smul_inv_smul₀ ht.ne', mul_assoc]
  have he' (z : X) : rayProduct k B J (t, z) = t ^ k * G z := by
    simp only [rayProduct, G, mul_assoc]
  simp_rw [he, he']
  rw [integral_const_mul, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume G ht.le,
    smul_eq_mul, ← mul_assoc, show Module.finrank ℝ X = 3 by simp [X, Weighted.X, Sobolev.Domain]]
  have h : t ^ m * t ^ 3 = t ^ k := by
    rw [← zpow_natCast t 3, ← zpow_add₀ ht.ne', show m + (↑(3 : ℕ) : ℤ) = k by exact hm,
      zpow_natCast]
  rw [h]

theorem singularProduct_integrable (hm : m + 3 = k)
    (hs : tsupport B ⊆ closedBall (axis d) (1 / 8))
    (hB : Continuous B) (hJ : Continuous J) (hk : HasCompactSupport J) :
    Integrable (singularProduct m B J) (positiveLine.prod volume) := by
  have hM : Measurable (singularProduct m B J) := by unfold singularProduct; fun_prop
  apply (integrable_prod_iff hM.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with t
    have hc : Continuous (fun x : X => singularProduct m B J (t, x)) := by
      unfold singularProduct
      simp only
      fun_prop
    exact hc.integrable_of_hasCompactSupport hk.mul_left
  · have H := (rayProduct_integrable k hs hB hJ hk).norm.integral_prod_left
    apply H.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have he := scale_integral (fun x => ‖B x‖) (fun x => ‖J x‖) hm ht'
    symm
    simpa only [singularProduct, rayProduct, norm_mul, Real.norm_of_nonneg
      (zpow_nonneg ht'.le m), Real.norm_of_nonneg (pow_nonneg ht'.le k)] using he

/-- The absolutely convergent pairing after integrating first in space. -/
theorem ray_pairing (hm : m + 3 = k) (hs : tsupport B ⊆ closedBall (axis d) (1 / 8))
    (hB : Continuous B) (hJ : Continuous J) (hk : HasCompactSupport J) :
    Integrable (fun x => ray m B x * J x) ∧
    (∫ x, ray m B x * J x) = ∫ t in Ioi (0 : ℝ), ∫ z, rayProduct k B J (t,z) := by
  have hi := singularProduct_integrable hm hs hB hJ hk
  have he (x : X) : ray m B x * J x = ∫ t, singularProduct m B J (t,x) ∂positiveLine := by
    simp only [ray, singularProduct, integral_mul_const, positiveLine]
  simp_rw [he]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hi, integral_prod _ hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun _ ht => scale_integral B J hm ht

/-- Equivalent order for performing the ray integration by parts. -/
theorem ray_pairing_space (hm : m + 3 = k) (hs : tsupport B ⊆ closedBall (axis d) (1 / 8))
    (hB : Continuous B) (hJ : Continuous J) (hk : HasCompactSupport J) :
    IntegralMatch (fun x => ray m B x * J x)
      (fun z => ∫ t in Ioi (0 : ℝ), rayProduct k B J (t,z)) := by
  have H := ray_pairing hm hs hB hJ hk
  have hi := rayProduct_integrable k hs hB hJ hk
  exact ⟨H.1, hi.integral_prod_right, H.2.trans ((integral_prod _ hi).symm.trans
    (integral_prod_symm _ hi))⟩

end Curvature.Extension.Radial
