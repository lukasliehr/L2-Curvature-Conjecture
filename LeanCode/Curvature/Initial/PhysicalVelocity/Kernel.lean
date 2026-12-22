import Curvature.Initial.PhysicalVelocity.Rectangles
import Curvature.Initial.Bounds.Integral

/-!
# Annular cuts and the two scalar kernels

For `st:physical-metric:word-transfer:estimate`, the section
over any Borel frequency set is the same normalized phase
integral with an annular input. Cutting contracts both the
ordinary and the radius-weighted input norms.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.PhysicalVelocity
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Sign Amplitude Dstar band supported p)
open Differentiate (T unit normalization)

def cut (f : Dstar) {E : Set Space} (hE : MeasurableSet E) : Dstar :=
  ⟨((Lp.memLp f.val).indicator hE).toLp _,band f,by
    filter_upwards [((Lp.memLp f.val).indicator hE).coeFn_toLp,supported f] with ξ he hs hx
    rw [he]
    by_cases h : ξ ∈ E
    · rw [indicator_of_mem h,hs hx]
    exact indicator_of_notMem h _⟩

theorem cut_ae (f : Dstar) {E : Set Space} (hE : MeasurableSet E) :
    ⇑(cut f hE).val =ᵐ[volume] E.indicator (⇑f.val) := ((Lp.memLp f.val).indicator hE).coeFn_toLp

theorem cut_norm (f : Dstar) {E : Set Space} (hE : MeasurableSet E) :
    ‖(cut f hE).val‖ ≤ ‖f.val‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cut_ae f hE] with ξ he
  rw [he]
  by_cases hx : ξ ∈ E <;> simp [hx]

theorem cut_weighted (f : Dstar) {E : Set Space} (hE : MeasurableSet E) :
    ‖(Inversion.radius (cut f hE)).val‖ ≤ ‖(Inversion.radius f).val‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cut_ae f hE,Inversion.radius_ae f,Inversion.radius_ae (cut f hE)]
    with ξ he h₁ h₂
  rw [h₁,h₂,he]
  by_cases hx : ξ ∈ E <;> simp [hx]
  positivity

abbrev one : Amplitude := fun _ => 1

theorem one_bounded : Bounds.Bounded one :=
  ⟨measurable_const,1,zero_le_one,fun _ => norm_one.le⟩

def kernel (v : Seed) (f : Dstar) (x ξ : Space) :=
  (normalization : ℂ) * Bounds.kernel v one f.val x ξ

def weighted (v : Seed) (f : Dstar) (g h : Field) (x ξ : Space) :=
  (weight g h x : ℂ) * kernel v f x ξ

theorem kernel_measurable {v : Seed} (hv : Measurable v) (f : Dstar) :
    Measurable (Function.uncurry (kernel v f)) :=
  measurable_const.mul (Bounds.joint hv one_bounded (Lp.stronglyMeasurable f.val).measurable)

theorem kernel_integrable {v : Seed} (hv : Measurable v) (f : Dstar) (x : Space) :
    Integrable (kernel v f x) volume :=
  (Bounds.section_integrable hv one_bounded (Bounds.annular f) x).const_mul _

theorem kernel_section (v : Seed) (f : Dstar) {E : Set Space} (hE : MeasurableSet E) (x : Space) :
    (∫ ξ in E, kernel v f x ξ) = T v one (cut f hE).val x := by
  rw [← Bounds.scalar,Bounds.integral,Complex.real_smul,← integral_indicator hE,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [cut_ae f hE] with ξ he
  by_cases hx : ξ ∈ E <;> by_cases hz : ξ = 0 <;>
    simp [kernel,Bounds.kernel,he,hx,hz]

theorem output_eq (v : Seed) (f : Dstar) (a : Amplitude) :
    output (kernel v f) a = T v a f.val := by
  rw [← Bounds.scalar]
  funext x
  rw [output,Bounds.integral,Complex.real_smul,← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun ξ => by
    by_cases hz : ξ = 0 <;> simp [modified,kernel,Bounds.kernel,one,hz,mul_assoc]

variable {g h : Field} {u : Seed} (D : Input g h u)
theorem weighted_section (σ : Sign) (f : Dstar) {E : Set Space}
    (hE : MeasurableSet E) (x : Space) :
    (∫ ξ in E, weighted (p u σ) f g h x ξ) =
      weight g h x • T (p u σ) one (cut f hE).val x := by
  rw [← kernel_section,Complex.real_smul,← integral_const_mul]
  rfl

include D in
theorem Input.output_partial (σ : Sign) (f : Dstar) (i : I) :
    output (weighted (p u σ) f g h) (divided g h u σ i) =
      T (p u σ) (Differentiate.partialX i (correction g h u σ)) f.val := by
  rw [← output_eq]
  funext x
  apply integral_congr_ae
  exact .of_forall fun ξ => by rw [modified,weighted,modified,mul_comm _ (kernel _ _ _ _),
    mul_assoc,D.cancel σ i (x,unit ξ)]

end Curvature.Initial.PhysicalVelocity
