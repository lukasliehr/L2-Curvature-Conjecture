import Curvature.Heat.Setting.Conjugation.Lift
import Curvature.Heat.Plane

/-!
# Fibrewise real structure and the metric connection

The conjugation in the chosen coordinates is the intrinsic
reflection of the imaginary component. Thus its action on the
graph does not depend on regularity of the measurable frame.
-/

open Filter MeasureTheory Set Bundle
open scoped ENNReal InnerProductSpace ComplexConjugate Topology Manifold Bundle ContDiff
noncomputable section

namespace Curvature.Heat
attribute [local instance] InnerProductSpace.complexToReal

namespace Plane.Fibre
open Sobolev Complexified

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

def reflection : Conjugation (Complexified E) :=
  Conjugation.scalar.rows (Fin (Module.finrank ℝ E))

theorem reflection_pair (u v : E) :
    (reflection E).J (ofPair u v) = ofPair u (-v) := by
  apply PiLp.ext
  intro i
  change conj (ofPair u v i) = _
  simp [ofPair]

theorem reflection_eq (z : Complexified E) :
    (reflection E).J z = ofPair (realPart E z) (-imag z) := by
  obtain ⟨u,v,rfl⟩ := decompose z
  rw [reflection_pair,realPart_ofPair,imag_ofPair]

theorem reflection_fixed (z : Complexified E) :
    (reflection E).J z = z ↔ imag z = 0 := by
  obtain ⟨u,v,rfl⟩ := decompose z
  rw [reflection_pair,imag_ofPair]
  constructor
  · intro h
    have hh := (ofPair_injective h).2
    have hs : (2:ℝ) • v = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hh.symm
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  · intro h
    rw [h,neg_zero]

omit [FiniteDimensional ℝ E] in
theorem reflection_real (a : ℝ) (z : Complexified E) :
    (reflection E).J ((a:ℂ) • z) = (a:ℂ) • (reflection E).J z := by
  rw [Complex.coe_smul,Complex.coe_smul,map_smul]

theorem reflection_extend {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (e : E ≃ₗᵢ[ℝ] F) (z : Complexified E) :
    (reflection F).J (extend e z) = extend e ((reflection E).J z) := by
  obtain ⟨u,v,rfl⟩ := decompose z
  rw [extend_pair,reflection_pair,reflection_pair,extend_pair,map_neg]

end Plane.Fibre

namespace Plane.BundleData
open Sobolev Complexified

set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
variable (B : BundleData) {c : ℝ} (P : Comparable c)

def reflect (s : B.Section) : B.Section := fun x => (Fibre.reflection (B.V x)).J (s x)

def reflectForm (z : B.Form) : B.Form :=
  fun x i => (Fibre.reflection (B.V x)).J (z x i)

theorem reflect_eq (s : B.Section) : B.reflect s = B.complex (B.re s) (-B.im s) :=
  funext fun _ => Fibre.reflection_eq _ _

theorem re_reflect (s : B.Section) : B.re (B.reflect s) = B.re s := by
  rw [B.reflect_eq,B.re_complex]

theorem im_reflect (s : B.Section) : B.im (B.reflect s) = -B.im s := by
  rw [B.reflect_eq,B.im_complex]

theorem reflect_test {s : B.Section} (hs : s ∈ B.tests) : B.reflect s ∈ B.tests := by
  constructor
  · rw [SmoothOn,B.re_reflect,B.im_reflect]
    exact ⟨hs.1.1,hs.1.2.neg_section⟩
  · obtain ⟨K,hK,h⟩ := hs.2
    exact ⟨K,hK,fun x hx => by rw [reflect,h x hx,map_zero]⟩

def reflectTest (s : B.tests) : B.tests := ⟨_,B.reflect_test s.property⟩

def reflectFormTest (s : B.formTests) : B.formTests :=
  ⟨B.reflectForm s.val,fun i => B.reflect_test (s.property i)⟩

theorem cov_reflect {s : B.Section} (hs : B.SmoothOn s univ) (x : X) (i : Fin 2) :
    B.cov (B.reflect s) x i = (Fibre.reflection (B.V x)).J (B.cov s x i) := by
  have hi := (B.regularAt hs isOpen_univ (mem_univ x)).2
  have hn : B.D (-B.im s) x = -B.D (B.im s) x := by
    simpa only [neg_one_smul] using B.D.isCovariantDerivativeOnUniv.smul_const (-1:ℝ) hi
  rw [cov,along,B.re_reflect,B.im_reflect,hn,cov,along,Fibre.reflection_pair]
  rfl

theorem testDeriv_reflect (s : B.tests) :
    B.testDeriv (B.reflectTest s) = B.reflectFormTest (B.testDeriv s) :=
  Subtype.ext (funext fun x => funext fun i => B.cov_reflect s.property.1 x i)

def conjugation : Conjugation B.ModelC :=
  Fibre.reflection (Hilbert.Sections.Model (Module.finrank ℝ B.A))

def formConjugation : Conjugation (Rows B.ModelC) := B.conjugation.rows (Fin 2)

theorem encode_reflect (s : B.Section) (x : X) :
    B.conjugation.J (B.coords.encode s x) = B.coords.encode (B.reflect s) x :=
  Fibre.reflection_extend _ (B.frame.iso x) (s x)

theorem change_reflect (z : B.Form) (A : X → Mat) (x : X) (i : Fin 2) :
    (Fibre.reflection (B.V x)).J (B.change A z x i) = B.change A (B.reflectForm z) x i := by
  simp only [change,transform,LinearMap.coe_mk,AddHom.coe_mk,map_sum,Fibre.reflection_real]
  rfl

theorem encode_reflectForm (z : B.Form) (x : X) :
    B.formConjugation.J ((B.formCoords P).encode z x) =
      (B.formCoords P).encode (B.reflectForm z) x := by
  apply PiLp.ext
  intro i
  change B.conjugation.J ((B.formCoords P).encode z x i) = _
  rw [B.form_encode,B.form_encode,B.encode_reflect,B.encode,B.encode]
  exact congrArg (B.iso x) (B.change_reflect z P.read x i)

end Plane.BundleData
end Curvature.Heat
