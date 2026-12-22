import Curvature.Initial.CapArea
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Angle and azimuth on the round sphere

For `st:fm149-1:chord` fix a centre and any orthonormal basis of its
orthogonal plane. The poles and the longitude of azimuth zero form a closed
half great circle. Its complement is the homeomorphic image of the open
rectangle of angles and azimuths. The azimuth is the argument of the
reflected horizontal part, shifted by `π`, so no case distinction is needed.
-/

open Filter MeasureTheory Metric Set Module
open scoped ENNReal Real RealInnerProductSpace Topology ContDiff Pointwise
noncomputable section

namespace Curvature.AngularCutoff.Chord
open Angular (Sphere Space σ planeAt planeAt_eq roundAngle)
open Initial.CapArea (Frame)

variable {α : Sphere} (E : Frame α)

theorem basis_inner (i j : Fin 2) :
    ⟪(E i).val, (E j).val⟫ = if i = j then (1 : ℝ) else 0 :=
  orthonormal_iff_ite.mp E.orthonormal i j

theorem centre_inner (i : Fin 2) : ⟪α.val, (E i).val⟫ = 0 := by
  rw [← Submodule.mem_orthogonal_singleton_iff_inner_right, ← planeAt_eq]
  exact (E i).property

theorem centre_self : ⟪α.val, α.val⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]

/-- The horizontal unit vector of azimuth `φ`. -/
def ray (φ : ℝ) : Space := Real.cos φ • (E 0).val + Real.sin φ • (E 1).val

theorem ray_inner (φ : ℝ) : ⟪α.val, ray E φ⟫ = 0 := by
  simp only [ray, inner_add_right, real_inner_smul_right, centre_inner, mul_zero, add_zero]

theorem ray_self (φ : ℝ) : ⟪ray E φ, ray E φ⟫ = 1 := by
  simp only [ray, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    basis_inner, if_true, one_ne_zero, zero_ne_one, if_false]
  linear_combination Real.sin_sq_add_cos_sq φ

theorem ray_norm (φ : ℝ) : ‖ray E φ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, ray_self, one_pow]

theorem ray_smooth : ContDiff ℝ ∞ (ray E) :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

private theorem circle_norm {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) (φ : ℝ) :
    ‖a • α.val + b • ray E φ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ray_self, centre_self, ray_inner, real_inner_comm α.val (ray E φ)]
  linear_combination h

/-- The point with angle `p.1` from the centre and azimuth `p.2`. -/
def angular (p : ℝ × ℝ) : Sphere :=
  ⟨Real.cos p.1 • α.val + Real.sin p.1 • ray E p.2,
    mem_sphere_zero_iff_norm.mpr (circle_norm E (Real.cos_sq_add_sin_sq p.1) p.2)⟩

theorem angular_coe (p : ℝ × ℝ) :
    (angular E p).val = Real.cos p.1 • α.val + Real.sin p.1 • ray E p.2 := rfl

theorem angular_smooth : ContDiff ℝ ∞ (fun p => (angular E p).val) :=
  ((Real.contDiff_cos.comp contDiff_fst).smul contDiff_const).add
    ((Real.contDiff_sin.comp contDiff_fst).smul ((ray_smooth E).comp contDiff_snd))

theorem angular_continuous : Continuous (angular E) :=
  (angular_smooth E).continuous.subtype_mk _

theorem angular_height (p : ℝ × ℝ) : ⟪α.val, (angular E p).val⟫ = Real.cos p.1 := by
  rw [angular_coe, inner_add_right, real_inner_smul_right, real_inner_smul_right, ray_inner,
    centre_self]
  ring

theorem angular_first (p : ℝ × ℝ) :
    ⟪(angular E p).val, (E 0).val⟫ = Real.sin p.1 * Real.cos p.2 := by
  simp only [angular_coe, ray, inner_add_left, real_inner_smul_left, centre_inner, basis_inner,
    if_true, one_ne_zero, if_false]
  ring

theorem angular_second (p : ℝ × ℝ) :
    ⟪(angular E p).val, (E 1).val⟫ = Real.sin p.1 * Real.sin p.2 := by
  simp only [angular_coe, ray, inner_add_left, real_inner_smul_left, centre_inner, basis_inner,
    if_true, zero_ne_one, if_false]
  ring

/-- The first coordinate is the angle from the centre, including both poles. -/
theorem angular_angle {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 π) : roundAngle α (angular E p) = p.1 := by
  rw [roundAngle, angular_height, Real.arccos_cos hp.1 hp.2]

theorem expansion (w : Sphere) : w.val = ⟪α.val, w.val⟫ • α.val +
    (⟪w.val, (E 0).val⟫ • (E 0).val + ⟪w.val, (E 1).val⟫ • (E 1).val) := by
  have h := Initial.CapArea.lift_drop E w.val
  rw [Initial.CapArea.lift_eq, Fin.sum_univ_two, Initial.CapArea.drop_coord,
    Initial.CapArea.drop_coord, Initial.CapArea.height] at h
  rw [h, real_inner_comm, add_sub_cancel]

theorem square_sum (w : Sphere) :
    ⟪w.val, (E 0).val⟫ ^ 2 + ⟪w.val, (E 1).val⟫ ^ 2 = 1 - ⟪α.val, w.val⟫ ^ 2 := by
  have h := congrArg (fun x => ⟪w.val, x⟫) (expansion E w)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [centre_self (α := w), real_inner_comm α.val w.val] at h
  linear_combination -h

/-- The closed half great circle formed by the two poles and the longitude
of azimuth zero. -/
def omitted : Set Sphere := {w | ⟪w.val, (E 1).val⟫ = 0 ∧ 0 ≤ ⟪w.val, (E 0).val⟫}

theorem omitted_closed : IsClosed (omitted E) :=
  (isClosed_eq (f := fun w : Sphere => ⟪w.val, (E 1).val⟫) (by fun_prop) continuous_const).inter
    (isClosed_le (g := fun w : Sphere => ⟪w.val, (E 0).val⟫) continuous_const (by fun_prop))

/-- The omitted set consists of the two poles and one longitude. -/
theorem omitted_eq : omitted E = (fun θ => angular E (θ, 0)) '' Icc 0 π := by
  ext w
  constructor
  · rintro ⟨h₁, h₀⟩
    refine ⟨roundAngle α w, Angular.roundAngle_mem α w, Subtype.ext ?_⟩
    have hs := square_sum E w
    rw [h₁, zero_pow two_ne_zero, add_zero] at hs
    change Real.cos (roundAngle α w) • α.val + Real.sin (roundAngle α w) • ray E 0 = w.val
    conv_rhs => rw [expansion E w, h₁, zero_smul, add_zero]
    rw [Angular.cos_roundAngle, roundAngle, Real.sin_arccos, ← hs, Real.sqrt_sq h₀, ray,
      Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  · rintro ⟨θ, hθ, rfl⟩
    change ⟪(angular E (θ, 0)).val, (E 1).val⟫ = 0 ∧ 0 ≤ ⟪(angular E (θ, 0)).val, (E 0).val⟫
    rw [angular_second, angular_first, Real.sin_zero, Real.cos_zero, mul_zero, mul_one]
    exact ⟨rfl, Real.sin_nonneg_of_mem_Icc hθ⟩

theorem centre_omitted : α ∈ omitted E := by
  change ⟪α.val, (E 1).val⟫ = 0 ∧ 0 ≤ ⟪α.val, (E 0).val⟫
  rw [centre_inner, centre_inner]
  exact ⟨rfl, le_rfl⟩

theorem antipode_omitted : -α ∈ omitted E := by
  change ⟪-α.val, (E 1).val⟫ = 0 ∧ 0 ≤ ⟪-α.val, (E 0).val⟫
  rw [inner_neg_left, inner_neg_left, centre_inner, centre_inner, neg_zero]
  exact ⟨rfl, le_rfl⟩

/-- The omitted set has zero surface measure. Its cone lies in a plane. -/
theorem omitted_null : σ (omitted E) = 0 := by
  rw [Angular.sphere_cone (omitted_closed E).measurableSet]
  have hne : (E 1).val ≠ 0 := by
    intro h
    have hh := basis_inner E 1 1
    rw [h, inner_zero_left, if_pos rfl] at hh
    exact zero_ne_one hh
  have hs : Ioo (0 : ℝ) 1 • (Subtype.val '' omitted E) ⊆
      ((ℝ ∙ (E 1).val)ᗮ : Submodule ℝ Space) := by
    rintro _ ⟨r, -, _, ⟨w, hw, rfl⟩, rfl⟩
    change r • w.val ∈ (ℝ ∙ (E 1).val)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_smul_left, hw.1, mul_zero]
  have ht : (ℝ ∙ (E 1).val)ᗮ ≠ ⊤ := by
    intro h
    have hh : (E 1).val ∈ (ℝ ∙ (E 1).val)ᗮ := h ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hh
    exact hne (inner_self_eq_zero.mp hh)
  rw [measure_mono_null hs (Measure.addHaar_submodule volume _ ht), mul_zero]

/-- The azimuth in `(0,2π]`. It is continuous off the omitted set. -/
def azimuth (w : Sphere) : ℝ :=
  π + Complex.arg ⟨-⟪w.val, (E 0).val⟫, -⟪w.val, (E 1).val⟫⟩

/-- The open rectangle of angles and azimuths. -/
def rectangle : Set (ℝ × ℝ) := Ioo 0 π ×ˢ Ioo 0 (2 * π)

theorem slit {w : Sphere} (hw : w ∈ (omitted E)ᶜ) :
    (⟨-⟪w.val, (E 0).val⟫, -⟪w.val, (E 1).val⟫⟩ : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hh
  push Not at hh
  exact hw ⟨neg_eq_zero.mp hh.2, by linarith [show -⟪w.val, (E 0).val⟫ ≤ 0 from hh.1]⟩

theorem azimuth_angular {p : ℝ × ℝ} (hp : p ∈ rectangle) : azimuth E (angular E p) = p.2 := by
  have hs := Real.sin_pos_of_mem_Ioo hp.1
  have he : (⟨-⟪(angular E p).val, (E 0).val⟫, -⟪(angular E p).val, (E 1).val⟫⟩ : ℂ) =
      (Real.sin p.1 : ℂ) * (Complex.cos ((p.2 - π : ℝ) : ℂ) +
        Complex.sin ((p.2 - π : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi, Real.sin_sub_pi,
      angular_first, angular_second]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  rw [azimuth, he, Complex.arg_mul_cos_add_sin_mul_I hs
    ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩]
  ring

theorem angular_compl {p : ℝ × ℝ} (hp : p ∈ rectangle) : angular E p ∈ (omitted E)ᶜ := by
  rintro ⟨h₁, h₀⟩
  rw [angular_second] at h₁
  rw [angular_first] at h₀
  have hs := Real.sin_pos_of_mem_Ioo hp.1
  have h₂ := (mul_eq_zero.mp h₁).resolve_left hs.ne'
  have h₃ : p.2 = π := by
    have h := Real.sin_eq_zero_iff_of_lt_of_lt (x := p.2 - π)
      (by linarith [hp.2.1]) (by linarith [hp.2.2])
    rw [Real.sin_sub_pi, h₂, neg_zero] at h
    linarith [h.mp rfl]
  rw [h₃, Real.cos_pi] at h₀
  linarith

theorem height_abs {w : Sphere} (hw : w ∈ (omitted E)ᶜ) : ⟪α.val, w.val⟫ ^ 2 < 1 := by
  by_contra h
  have hs := square_sum E w
  have h₀ : ⟪w.val, (E 0).val⟫ = 0 := by nlinarith [sq_nonneg ⟪w.val, (E 1).val⟫]
  have h₁ : ⟪w.val, (E 1).val⟫ = 0 := by nlinarith [sq_nonneg ⟪w.val, (E 0).val⟫]
  exact hw ⟨h₁, h₀.ge⟩

theorem angular_coordinates {w : Sphere} (hw : w ∈ (omitted E)ᶜ) :
    (roundAngle α w, azimuth E w) ∈ rectangle ∧ angular E (roundAngle α w, azimuth E w) = w := by
  have hh := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp (height_abs E hw))
  have hθ : roundAngle α w ∈ Ioo 0 π :=
    ⟨Real.arccos_pos.mpr hh.2, Real.arccos_lt_pi.mpr hh.1⟩
  have hz := slit E hw
  have hn : ‖(⟨-⟪w.val, (E 0).val⟫, -⟪w.val, (E 1).val⟫⟩ : ℂ)‖ = Real.sin (roundAngle α w) := by
    rw [Complex.norm_def, Complex.normSq_mk, roundAngle, Real.sin_arccos, ← square_sum E w]
    congr 1
    ring
  have hc := Complex.norm_mul_cos_arg (⟨-⟪w.val, (E 0).val⟫, -⟪w.val, (E 1).val⟫⟩ : ℂ)
  have hd := Complex.norm_mul_sin_arg (⟨-⟪w.val, (E 0).val⟫, -⟪w.val, (E 1).val⟫⟩ : ℂ)
  rw [hn] at hc hd
  refine ⟨⟨hθ, ?_⟩, Subtype.ext ?_⟩
  · have h₁ := Complex.neg_pi_lt_arg (⟨-⟪w.val, (E 0).val⟫, -⟪w.val, (E 1).val⟫⟩ : ℂ)
    have h₂ := lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.mp hz).1
    change 0 < azimuth E w ∧ azimuth E w < 2 * π
    unfold azimuth
    constructor <;> linarith
  · have h₀ : Real.sin (roundAngle α w) * Real.cos (azimuth E w) = ⟪w.val, (E 0).val⟫ := by
      rw [azimuth, add_comm, Real.cos_add_pi, mul_neg, hc, neg_neg]
    have h₁ : Real.sin (roundAngle α w) * Real.sin (azimuth E w) = ⟪w.val, (E 1).val⟫ := by
      rw [azimuth, add_comm, Real.sin_add_pi, mul_neg, hd, neg_neg]
    conv_rhs => rw [expansion E w, ← h₀, ← h₁, ← Angular.cos_roundAngle]
    rw [angular_coe, ray, smul_add, smul_smul, smul_smul]

theorem azimuth_continuous : ContinuousOn (azimuth E) (omitted E)ᶜ := by
  intro w hw
  have h : Continuous (fun w : Sphere =>
      Complex.equivRealProdCLM.symm (-⟪w.val, (E 0).val⟫, -⟪w.val, (E 1).val⟫)) := by fun_prop
  have hh : ContinuousAt (fun w : Sphere => Complex.arg
      (Complex.equivRealProdCLM.symm (-⟪w.val, (E 0).val⟫, -⟪w.val, (E 1).val⟫))) w :=
    ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (slit E hw)) h.continuousAt
  exact (continuousAt_const.add hh).continuousWithinAt

/-- Angle and azimuth are homeomorphic coordinates off the omitted set. -/
def angularChart : OpenPartialHomeomorph (ℝ × ℝ) Sphere where
  toFun := angular E
  invFun w := (roundAngle α w, azimuth E w)
  source := rectangle
  target := (omitted E)ᶜ
  map_source' _ hp := angular_compl E hp
  map_target' _ hw := (angular_coordinates E hw).1
  left_inv' _ hp := Prod.ext (angular_angle E (Ioo_subset_Icc_self hp.1)) (azimuth_angular E hp)
  right_inv' _ hw := (angular_coordinates E hw).2
  open_source := isOpen_Ioo.prod isOpen_Ioo
  open_target := (omitted_closed E).isOpen_compl
  continuousOn_toFun := (angular_continuous E).continuousOn
  continuousOn_invFun := ContinuousOn.prodMk
    (Real.continuous_arccos.comp (by fun_prop)).continuousOn (azimuth_continuous E)

end Curvature.AngularCutoff.Chord
