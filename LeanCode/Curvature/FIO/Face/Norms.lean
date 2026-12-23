import Curvature.FIO.Face.Lengths

/-!
# Norm bounds on an optical face

For `st:fd140-1:shear`, `st:fd140-1:d-gradient` and `st:p1-source:derivative`. Sums, multiples and
products of functions with bounded norms, comparison of functions on the closed slab, and the mixed
products of `st:fd140-1:mixed-products` for real functions which are continuous on the closed slab.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.FIO.Face

open Angular (Space Sphere)
open Optical Optical.AngularGeometry
open Optical.Buffer (BufferSlab)

section Bounds
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} {c d : ℝ} {q : ℝ≥0∞}

theorem bound_add (hq : 1 ≤ q) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : eLpNorm f q μ ≤ ENNReal.ofReal c)
    (h' : eLpNorm g q μ ≤ ENNReal.ofReal d) :
    eLpNorm (fun x => f x + g x) q μ ≤ ENNReal.ofReal (c + d) := by
  rw [ENNReal.ofReal_add hc hd]
  exact (eLpNorm_add_le hf hg hq).trans (add_le_add h h')

theorem bound_scale {a : ℝ} (ha : 0 ≤ a) (h : eLpNorm f q μ ≤ ENNReal.ofReal c) :
    eLpNorm (fun x => a * f x) q μ ≤ ENNReal.ofReal (a * c) := by
  refine (eLpNorm_const_smul_le (c := a) (f := f)).trans ?_
  rw [ENNReal.ofReal_mul ha,Real.enorm_of_nonneg ha]
  exact mul_le_mul_right h _

/-- Hölder's inequality for products with bounded factors. -/
theorem bound_product {r s : ℝ≥0∞} [ENNReal.HolderTriple r q s] (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hc : 0 ≤ c) (h : eLpNorm f r μ ≤ ENNReal.ofReal c)
    (h' : eLpNorm g q μ ≤ ENNReal.ofReal d) :
    eLpNorm (fun x => f x * g x) s μ ≤ ENNReal.ofReal (c * d) := by
  rw [ENNReal.ofReal_mul hc]
  exact (eLpNorm_smul_le_mul_eLpNorm hg hf).trans (mul_le_mul' h h')

theorem holder_four : ENNReal.HolderTriple 4 4 2 :=
  ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩

end Bounds

section Face
variable {S K : ℝ} {B : BufferSlab S K} {θ : Sphere} {f g : ℝ × Space → ℝ} {q : ℝ≥0∞} (z : ℝ)

/-- Pointwise bounds on the closed slab give bounds of the norms on a face. -/
theorem face_mono (h : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → |f p| ≤ g p) :
    norm B θ z q f ≤ norm B θ z q g :=
  eLpNorm_mono_ae_real ((PhaseSlab.face_ae B.phase (mem_univ θ) z).mono fun p hp => h p hp.1)

variable (C : OpticalFace B θ)
include C

/-- The product estimate of `st:fd140-1:mixed-products` for continuous real functions. -/
theorem OpticalFace.mixed_product_real (hf : ContinuousOn f (Icc 0 S ×ˢ univ))
    (hg : ContinuousOn g (Icc 0 S ×ˢ univ)) : norm B θ z 2 (fun p => f p * g p) ≤
      ENNReal.ofReal K ^ (1/2:ℝ) * (C.normQ z f * C.normS z g) := by
  have hm {f : ℝ × Space → ℝ} (hf : ContinuousOn f (Icc 0 S ×ˢ univ)) :
      Measurable ((levelSet B θ z).restrict fun p => ‖f p‖ₑ) :=
    ((hf.mono fun p hp => (⟨hp.1,mem_univ _⟩ : p ∈ Icc 0 S ×ˢ univ)).restrict.measurable).enorm
  have h := C.mixed_product z (hm hf) (hm hg)
  have h₁ : norm B θ z 2 (fun p => f p * g p) = norm B θ z 2 (fun p => ‖f p‖ₑ * ‖g p‖ₑ) := by
    rw [norm,← eLpNorm_enorm]
    exact congrArg (fun F => eLpNorm F 2 (measure B θ z)) (funext fun p => enorm_mul _ _)
  have h₂ : C.normQ z (fun p => ‖f p‖ₑ) = C.normQ z f := by
    simp only [OpticalFace.normQ,enorm_eq_self]
  have h₃ : C.normS z (fun p => ‖g p‖ₑ) = C.normS z g := by
    simp only [OpticalFace.normS,enorm_eq_self]
  rw [h₁,← h₂,← h₃]
  exact h

/-- The first estimate of `st:fd140-1:mixed-products` for a continuous real function. -/
theorem OpticalFace.mixed_bound_real (hf : ContinuousOn f (Icc 0 S ×ˢ univ)) :
    norm B θ z 2 f ≤ ENNReal.ofReal K * C.normS z f := by
  have h := C.mixed_product_real z continuousOn_const hf (f := fun _ => 1)
  have h₁ : C.normQ z (fun _ => (1:ℝ)) ≤ 1 := by
    have h := C.normQ_one z
    simp only [OpticalFace.normQ,enorm_one,enorm_eq_self] at h ⊢
    exact h
  simp only [one_mul] at h
  refine h.trans (mul_le_mul' ?_ (mul_le_of_le_one_left' h₁))
  refine (ENNReal.rpow_le_rpow_of_exponent_le ?_ (by norm_num : (1/2:ℝ) ≤ 1)).trans_eq
    (ENNReal.rpow_one _)
  exact ENNReal.one_le_ofReal.mpr B.one_le_Λ

end Face
end Curvature.FIO.Face
