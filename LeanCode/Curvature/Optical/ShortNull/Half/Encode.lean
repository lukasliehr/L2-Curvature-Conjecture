import Curvature.Heat.Plane.ScalarDomain

/-!
# The unit frame of the scalar line on square integrable classes

For `st:short-null:setting` (3). The measurable frame of the trivial
line gives a unitary map from ordinary scalar classes onto the classes
of the section form, for every Borel measure on the plane.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Optical.ShortNull
open Heat Heat.PlaneScalar
open Heat.Plane (Comparable X)
open Sobolev (L2Class Hs)

attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

theorem encode_eq (x : X) (z : ℂ) : encode x z = z • encode x 1 := by
  rw [← map_smul,smul_eq_mul,mul_one]

theorem encode_symm (x : X) (w : scalar.ModelC) : (encode x).symm w = ⟪encode x 1,w⟫_ℂ := by
  obtain ⟨z,rfl⟩ := (encode x).surjective w
  rw [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.inner_map_map]
  simp

theorem encode_measurable : Measurable fun x : X => encode x (1:ℂ) := by
  have h := (scalar.measurable_iff (sectionOf fun _ => 1)).mpr
    (scalar.borel_of_smooth ((smooth_section _).mpr contDiff_const))
  exact h

variable {μ : Measure X}

theorem encode_aestronglyMeasurable {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => encode x (f x)) μ := by
  simp only [encode_eq _ (f _)]
  exact hf.smul encode_measurable.aestronglyMeasurable

theorem decode_aestronglyMeasurable {f : X → scalar.ModelC} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => (encode x).symm (f x)) μ := by
  simp only [encode_symm]
  exact encode_measurable.aestronglyMeasurable.inner hf

theorem encode_memLp {f : X → ℂ} (hf : MemLp f 2 μ) : MemLp (fun x => encode x (f x)) 2 μ :=
  hf.congr_norm (encode_aestronglyMeasurable hf.1)
    (.of_forall fun x => ((encode x).norm_map _).symm)

theorem decode_memLp {f : X → scalar.ModelC} (hf : MemLp f 2 μ) :
    MemLp (fun x => (encode x).symm (f x)) 2 μ :=
  hf.congr_norm (decode_aestronglyMeasurable hf.1)
    (.of_forall fun x => ((encode x).symm.norm_map _).symm)

/-- Multiplication by the unit frame of the scalar line. -/
def encodeL2 (μ : Measure X) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp scalar.ModelC 2 μ where
  toFun f := (encode_memLp (Lp.memLp f)).toLp
  invFun f := (decode_memLp (Lp.memLp f)).toLp
  left_inv f := by
    apply Lp.ext
    filter_upwards [(decode_memLp (Lp.memLp (encode_memLp (Lp.memLp f)).toLp)).coeFn_toLp,
      (encode_memLp (Lp.memLp f)).coeFn_toLp] with x hx hy
    rw [hx,hy,LinearIsometryEquiv.symm_apply_apply]
  right_inv f := by
    apply Lp.ext
    filter_upwards [(encode_memLp (Lp.memLp (decode_memLp (Lp.memLp f)).toLp)).coeFn_toLp,
      (decode_memLp (Lp.memLp f)).coeFn_toLp] with x hx hy
    rw [hx,hy,LinearIsometryEquiv.apply_symm_apply]
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(encode_memLp (Lp.memLp (f+g))).coeFn_toLp,Lp.coeFn_add f g,
      Lp.coeFn_add (encode_memLp (Lp.memLp f)).toLp (encode_memLp (Lp.memLp g)).toLp,
      (encode_memLp (Lp.memLp f)).coeFn_toLp,(encode_memLp (Lp.memLp g)).coeFn_toLp]
      with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,h₃,Pi.add_apply,Pi.add_apply,h₄,h₅,map_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(encode_memLp (Lp.memLp (a • f))).coeFn_toLp,Lp.coeFn_smul a f,
      Lp.coeFn_smul a (encode_memLp (Lp.memLp f)).toLp,
      (encode_memLp (Lp.memLp f)).coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁,h₂,RingHom.id_apply,h₃,Pi.smul_apply,Pi.smul_apply,h₄,map_smul]
  norm_map' f := by
    change ‖(encode_memLp (Lp.memLp f)).toLp‖ = ‖f‖
    rw [Lp.norm_toLp,Lp.norm_def]
    exact congrArg ENNReal.toReal
      (eLpNorm_congr_norm_ae (.of_forall fun x => (encode x).norm_map _))

theorem encodeL2_ae (f : Lp ℂ 2 μ) : ⇑(encodeL2 μ f) =ᵐ[μ] fun x => encode x (f x) :=
  (encode_memLp (Lp.memLp f)).coeFn_toLp

theorem encodeL2_symm_ae (f : Lp scalar.ModelC 2 μ) :
    ⇑((encodeL2 μ).symm f) =ᵐ[μ] fun x => (encode x).symm (f x) :=
  (decode_memLp (Lp.memLp f)).coeFn_toLp

end Curvature.Optical.ShortNull
