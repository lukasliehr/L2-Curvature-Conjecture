import Curvature.Registration.Reference.Basic

/-!
# The future normal to the reference time levels

Raise the first coordinate covector and take its negative normalization.
Spacelikeness of the coordinate hyperplane gives the strict sign needed
for smoothness. The prescribed time orientation selects this sign and
makes the unit normal unique.

See `st:registration:reference-setting`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Reference

open Scalar (Target)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ,Target)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Target M] [IsManifold I ∞ M]
    (R : Reference M) {x : Target}

def dual (x : Target) : Target := (R.G x).inverse (EuclideanSpace.proj 0)

def scale (x : Target) : ℝ := (Real.sqrt (-(R.dual x 0)))⁻¹

def ν (x : Target) : Target := -R.scale x • R.dual x

theorem dual_apply (hx : x ∈ R.V) (w : Target) : R.G x (R.dual x) w = w 0 := by
  rw [dual,(R.isMetricOn.invertible x hx).self_apply_inverse]
  rfl

theorem dual_smooth : ContDiffOn ℝ ∞ R.dual R.V :=
  R.isMetricOn.smooth_inverse.clm_apply contDiffOn_const

theorem dual_neg (hx : x ∈ R.V) : R.dual x 0 < 0 := by
  let v : Target := R.dual x
  let e : Target := axis 0
  let t := v 0
  have he : e 0 = 1 := by simp [e,axis]
  have h₀ : R.G x v e = 1 := (R.dual_apply hx e).trans he
  have h₁ : R.G x e v = 1 := (R.isMetricOn.symm x hx e v).trans h₀
  have h₂ : R.G x v v = t := R.dual_apply hx v
  have hh : R.G x e e < 0 := R.time_timelike hx
  by_contra! h
  have ht : 0 ≤ t := h
  have hn : v - t • e ≠ 0 := by
    intro hz
    have hu := sub_eq_zero.mp hz
    rw [hu,map_smul (R.G x),smul_apply,smul_eq_mul] at h₀
    exact (mul_nonpos_of_nonneg_of_nonpos ht hh.le).not_gt (h₀.symm ▸ zero_lt_one)
  have hc : (v - t • e) 0 = 0 := by simp [t,he]
  have hp := R.space x hx _ hc hn
  change 0 < R.G x (v - t • e) (v - t • e) at hp
  rw [map_sub (R.G x),sub_apply,map_sub,map_sub,map_smul (R.G x),
    smul_apply,smul_apply,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,h₀,h₁,h₂] at hp
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hh.le]

theorem scale_pos (hx : x ∈ R.V) : 0 < R.scale x :=
  inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (R.dual_neg hx)))

theorem scale_smooth : ContDiffOn ℝ ∞ R.scale R.V := by
  let L : Target →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hs : ContDiffOn ℝ ∞ (fun x => -(R.dual x 0)) R.V :=
    (L.contDiff.comp_contDiffOn R.dual_smooth).neg
  exact (hs.sqrt (fun _ hx => (neg_pos.mpr (R.dual_neg hx)).ne')).inv
    (fun _ hx => (Real.sqrt_pos.mpr (neg_pos.mpr (R.dual_neg hx))).ne')

theorem ν_smooth : ContDiffOn ℝ ∞ R.ν R.V := R.scale_smooth.neg.smul R.dual_smooth

theorem ν_pair (hx : x ∈ R.V) (w : Target) :
    R.G x (R.ν x) w = -R.scale x * w 0 := by
  rw [ν,map_smul (R.G x),smul_apply,R.dual_apply hx,smul_eq_mul]

theorem ν_orthogonal (hx : x ∈ R.V) {w : Target} (hw : w 0 = 0) :
    R.G x (R.ν x) w = 0 := by rw [R.ν_pair hx,hw,mul_zero]

theorem ν_time (hx : x ∈ R.V) : 0 < R.ν x 0 :=
  mul_pos_of_neg_of_neg (neg_neg_of_pos (R.scale_pos hx)) (R.dual_neg hx)

theorem ν_unit (x : Target) (hx : x ∈ R.V) : R.G x (R.ν x) (R.ν x) = -1 := by
  let t := Real.sqrt (-(R.dual x 0))
  have ht : t ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr (R.dual_neg hx))).ne'
  have he : R.dual x 0 = -(t^2) := by
    rw [show t = _ from rfl,Real.sq_sqrt (neg_nonneg.mpr (R.dual_neg hx).le),neg_neg]
  rw [R.ν_pair hx]
  change -t⁻¹ * (-t⁻¹ * R.dual x 0) = -1
  rw [he]
  field_simp

theorem ν_future (hx : x ∈ R.V) : R.Future x (R.ν x) := by
  apply (R.future_iff_time hx _).mpr
  rw [R.ν_unit _ hx,R.ν_pair hx,show axis (0 : Fin 4) 0 = 1 by simp [axis],mul_one]
  exact ⟨neg_one_lt_zero,neg_neg_of_pos (R.scale_pos hx)⟩

theorem future_iff (hx : x ∈ R.V) (w : Target) :
    R.Future x w ↔ R.G x w w < 0 ∧ R.G x w (R.ν x) < 0 := by
  obtain ⟨p,hp,rfl⟩ := R.y.surjOn hx
  have hn := (R.Future_chart hp _).mp (R.ν_future hx)
  rw [R.Future_chart hp,R.G_apply hp,R.G_apply hp]
  exact DivCurl.TimeOrientation.future_iff_reference R.metric hn _

theorem future_iff_time_pos (hx : x ∈ R.V) (w : Target) :
    R.Future x w ↔ R.G x w w < 0 ∧ 0 < w 0 := by
  rw [R.future_iff hx,R.isMetricOn.symm _ hx w (R.ν x),R.ν_pair hx,neg_mul,
    neg_lt_zero,mul_pos_iff_of_pos_left (R.scale_pos hx)]

theorem ν_unique (hx : x ∈ R.V) {w : Target} (hu : R.G x w w = -1)
    (hf : R.Future x w) (ho : ∀ v : Target, v 0 = 0 → R.G x w v = 0) : w = R.ν x := by
  let e : Target := axis 0
  have he : e 0 = 1 := by simp [e,axis]
  let r := R.G x w e
  have hr : r < 0 := ((R.future_iff_time hx w).mp hf).2
  have hw : w = r • R.dual x := by
    apply (R.isMetricOn.invertible x hx).injective
    refine ContinuousLinearMap.ext fun v => ?_
    have h := ho (v - v 0 • e) (by simp [he])
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h
    rw [map_smul (R.G x),smul_apply,R.dual_apply hx,smul_eq_mul,h,mul_comm]
  have h₁ := R.ν_unit _ hx
  rw [hw,map_smul (R.G x),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,R.dual_apply hx] at hu
  rw [ν,map_smul (R.G x),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,R.dual_apply hx] at h₁
  have hs := mul_right_cancel₀ (R.dual_neg hx).ne (hu.trans h₁.symm)
  have he' : r = -R.scale x := (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right (by
    rw [neg_neg]
    exact (hr.trans (R.scale_pos hx)).ne)
  rw [hw,ν,he']

end Curvature.Registration.Reference
