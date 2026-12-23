import Curvature.FIO.Face.Norms

/-!
# Spatial derivative of the extended shear tensor

Lemma `st:fd140-1:shear`. The bound of `Bτ` in `L²_yL^∞_t` gives its bound in `L²`, and
`∇^P_Bχ = ∇^P_Bχ̂ + ½(Bτ)γ`. The other derivatives are bounded pointwise by `∇_Pχ`, `∇^P_Lχ`,
`∇^P_Bχ` and the product `|∇N||χ|`, which is estimated in `L⁴ · L⁴`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.FIO.Face

open Angular (Space Sphere)
open Dispersive.Rays (joint_B joint_L joint_N joint_diff joint_tau)
open Optical Optical.AngularGeometry
open Optical.Buffer (BufferSlab ordinaryLength ordinaryLength_nonneg)
open Optical.MassiveShear (chi_screen chiHat_screen)

section Lengths
variable {S K : ℝ} (B : BufferSlab S K) (θ : Sphere)

/-- The length `|∇^P_Nχ|` of the projected derivative along the normal of the section. -/
def normalChi (p : ℝ × Space) : ℝ :=
  B.phase.size p θ (B.phase.DP θ (fun q => two (B.phase.jet q θ).chi) p (B.phase.N p θ))

/-- The length `|∇χ̃|` of the slice derivative of the extended shear. -/
def gradChiLength (p : ℝ × Space) : ℝ := PhaseSlab.size B.slab p (gradChi B θ p)

private theorem continuous_nablaChi :
    ContinuousOn (ordinaryLength B.phase θ .nablaChi) (Icc 0 S ×ˢ univ) :=
  at_angle (screen_size B (chi_screen B.phase).nabla) θ

private theorem continuous_Lchi :
    ContinuousOn (ordinaryLength B.phase θ .Lchi) (Icc 0 S ×ˢ univ) :=
  at_angle (screen_size B ((chi_screen B.phase).DP joint_L)) θ

private theorem continuous_BchiHat :
    ContinuousOn (ordinaryLength B.phase θ .BchiHat) (Icc 0 S ×ˢ univ) :=
  at_angle (screen_size B ((chiHat_screen B.phase).DP joint_B)) θ

private theorem continuous_Bchi :
    ContinuousOn (ordinaryLength B.phase θ .Bchi) (Icc 0 S ×ˢ univ) :=
  at_angle (screen_size B ((chi_screen B.phase).DP joint_B)) θ

private theorem continuous_normalChi : ContinuousOn (normalChi B θ) (Icc 0 S ×ˢ univ) :=
  at_angle (screen_size B ((chi_screen B.phase).DP joint_N)) θ

private theorem continuous_chi :
    ContinuousOn (ordinaryLength B.phase θ .chi) (Icc 0 S ×ˢ univ) :=
  at_angle (screen_size B (chi_screen B.phase)) θ

private theorem continuous_gradN :
    ContinuousOn (ordinaryLength B.phase θ .gradN) (Icc 0 S ×ˢ univ) :=
  at_angle (turn_size B) θ

private theorem continuous_Btau :
    ContinuousOn (ordinaryLength B.phase θ .Btau) (Icc 0 S ×ˢ univ) :=
  at_angle (scalar_size B (joint_diff joint_tau joint_B)) θ

end Lengths

/-- **Lemma** `st:fd140-1:shear`. The derivatives `∇^P_Bχ`, `∇^P_Nχ`, the slice derivative `∇χ̃` of
the extended shear and the slice gradient `∇τ` in `L²` of an optical face, with a constant which
depends only on `K`. -/
theorem shear_gradient {K : ℝ} (hK : 1 ≤ K) : ∃ c : ℝ, 0 < c ∧
    ∀ {S : ℝ} (B : BufferSlab S K) (θ : Sphere) (C : OpticalFace B θ) (z : ℝ) {η M : ℝ},
      0 < η → η ≤ 1 → 0 ≤ M →
      norm B θ z 2 (ordinaryLength B.phase θ .nablaChi) +
        norm B θ z 2 (ordinaryLength B.phase θ .Lchi) ≤ ENNReal.ofReal (K * η) →
      norm B θ z 2 (ordinaryLength B.phase θ .BchiHat) +
        C.normS z (ordinaryLength B.phase θ .Btau) ≤ ENNReal.ofReal (K * η) →
      norm B θ z 4 (ordinaryLength B.phase θ .gradN) ≤ ENNReal.ofReal (M * η) →
      norm B θ z 4 (ordinaryLength B.phase θ .chi) ≤ ENNReal.ofReal (M * η) →
      norm B θ z 2 (ordinaryLength B.phase θ .Bchi) + norm B θ z 2 (normalChi B θ) +
        norm B θ z 2 (gradChiLength B θ) + norm B θ z 2 (ordinaryLength B.phase θ .gradtau) ≤
          ENNReal.ofReal (c * (1 + M ^ 2) * η) := by
  refine ⟨34 * K ^ 2,by positivity,fun {S} B θ C z {η M} hη hη₁ hM h₁ h₂ h₃ h₄ => ?_⟩
  set a := K * η with ha
  have ha₀ : 0 ≤ a := by positivity
  have hb₀ : 0 ≤ M * η := by positivity
  have hn (m) (p : ℝ × Space) : 0 ≤ ordinaryLength B.phase θ m p :=
    ordinaryLength_nonneg B.phase θ m p
  have hm {f : ℝ × Space → ℝ} (hf : ContinuousOn f (Icc 0 S ×ˢ univ)) :
      AEStronglyMeasurable f (measure B θ z) := Buffer.BufferSlab.face_measurable (B := B) hf z
  have n₁ := (le_add_right le_rfl).trans h₁
  have n₂ := (le_add_left le_rfl).trans h₁
  have n₃ := (le_add_right le_rfl).trans h₂
  have n₄ : norm B θ z 2 (ordinaryLength B.phase θ .Btau) ≤ ENNReal.ofReal (K * a) := by
    refine (C.mixed_bound_real z (continuous_Btau B θ)).trans ?_
    rw [ENNReal.ofReal_mul (by linarith)]
    exact mul_le_mul_right ((le_add_left le_rfl).trans h₂) _
  have hKa : 0 ≤ K * a := mul_nonneg (by linarith) ha₀
  -- the incoming derivative
  have n₅ : norm B θ z 2 (ordinaryLength B.phase θ .Bchi) ≤ ENNReal.ofReal (a + K * a) := by
    refine (face_mono z fun p hp => ?_).trans (bound_add one_le_two (hm (continuous_BchiHat B θ))
      (hm (continuous_Btau B θ)) ha₀ hKa n₃ n₄)
    rw [abs_of_nonneg (hn .Bchi p)]
    exact Buffer.DP_chi_le B.phase θ hp _
  -- the normal derivative
  have n₆ : norm B θ z 2 (normalChi B θ) ≤ ENNReal.ofReal (1/2 * (a + (a + K * a))) := by
    refine (face_mono z fun p hp => ?_).trans (bound_scale (a := 1/2) (by norm_num)
      (bound_add one_le_two (hm (continuous_Lchi B θ)) (hm (continuous_Bchi B θ)) ha₀
        (add_nonneg ha₀ hKa) n₂ n₅))
    rw [abs_of_nonneg (show 0 ≤ normalChi B θ p from B.phase.size_nonneg _),one_div,
      inv_mul_eq_div]
    exact DP_normal_le θ _ p
  have hc₀ : 0 ≤ 1/2 * (a + (a + K * a)) := by positivity
  have n₇ := bound_add one_le_two (hm (continuous_nablaChi B θ)) (hm (continuous_normalChi B θ))
    ha₀ hc₀ n₁ n₆
  have hd₀ := add_nonneg ha₀ hc₀
  -- the product
  have n₈ : norm B θ z 2 (fun p => ordinaryLength B.phase θ .chi p *
      ordinaryLength B.phase θ .gradN p) ≤ ENNReal.ofReal (M * η * (M * η)) := by
    haveI := holder_four
    exact bound_product (hm (continuous_chi B θ)) (hm (continuous_gradN B θ)) hb₀ h₄ h₃
  -- the slice derivative of the extension
  have n₉ : norm B θ z 2 (gradChiLength B θ) ≤ ENNReal.ofReal
      (8 * (a + 1/2 * (a + (a + K * a)) + 2 * (M * η * (M * η)))) := by
    refine (face_mono z fun p hp => ?_).trans (bound_scale (a := 8) (by norm_num)
      (bound_add one_le_two ((hm (continuous_nablaChi B θ)).add (hm (continuous_normalChi B θ)))
        (((hm (continuous_chi B θ)).mul (hm (continuous_gradN B θ))).const_mul 2) hd₀
          (by positivity) n₇ (bound_scale zero_le_two n₈)))
    rw [abs_of_nonneg (show 0 ≤ gradChiLength B θ p from PhaseSlab.size_nonneg B.slab _)]
    exact gradChi_le hp
  -- the gradient of the trace
  have n₁₀ : norm B θ z 2 (ordinaryLength B.phase θ .gradtau) ≤ ENNReal.ofReal
      (4 * (a + 1/2 * (a + (a + K * a)))) := by
    refine (face_mono z fun p hp => ?_).trans (bound_scale (a := 4) (by norm_num) n₇)
    rw [abs_of_nonneg (hn .gradtau p)]
    exact gradtau_le hp
  refine (add_le_add (add_le_add (add_le_add n₅ n₆) n₉) n₁₀).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have k₁ : a ≤ K ^ 2 * η := by
    rw [ha]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hη.le
  have k₂ : K * a = K ^ 2 * η := by
    rw [ha]
    ring
  have k₃ : M * η * (M * η) ≤ K ^ 2 * (M ^ 2 * η) := by
    have e₁ : M * η * (M * η) ≤ M ^ 2 * η := by nlinarith [mul_nonneg (sq_nonneg M) hη.le]
    have e₂ : 0 ≤ M ^ 2 * η := by positivity
    nlinarith
  have k₄ : 0 ≤ K ^ 2 * (M ^ 2 * η) := by positivity
  nlinarith

end Curvature.FIO.Face
