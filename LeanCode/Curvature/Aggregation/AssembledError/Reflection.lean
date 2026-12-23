import Curvature.Aggregation.AssembledError.Covector
import Curvature.Strichartz.Parametrix.Derivatives
import Curvature.Strichartz.Parametrix.Windows

/-!
# Reflection of the frequency and complex conjugation

For `st:active-error:assembled:half-waves`. Put `g(ξ) = conj f(-ξ)`. This map preserves annular
data and all radial weights in `L²(dξ)`. If the phases satisfy `u(x,ω) = -v(x,-ω)` then
`S_v f = conj (S_u g)`. The wave operator and the differential commute with conjugation, and the
observer length of a covector is preserved.
-/

open Filter Manifold MeasureTheory Set IsManifold Module
open scoped Curvature.Optical.Slab ComplexConjugate ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.AssembledError

open Angular (ChartPlane Space Sphere)
open Initial.Differentiate (unit unit_apply)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab (diff side_unique)
open Optical.PhaseSlab (exists_slice_frame)
open Optical.SlabCalculus (Regular box box_linear)
open Strichartz (Annular radialPower radialPower_aestronglyMeasurable radialPower_norm spectralNorm)

section Data

variable {f : Space → ℂ}

/-- The reflected datum `g(ξ) = conj f(-ξ)`. -/
def reflected (f : Space → ℂ) (ξ : Space) : ℂ := conj (f (-ξ))

theorem reflected_annular (hf : Annular f) : Annular (reflected f) := by
  obtain ⟨r₁,r₂,h₁,h₂,h₃⟩ := hf.support
  have h₄ := Measure.measurePreserving_neg (volume : Measure Space)
  refine ⟨?_,r₁,r₂,h₁,h₂,?_⟩
  · exact (hf.memLp.comp_measurePreserving h₄).star
  · refine (h₄.quasiMeasurePreserving.ae h₃).mono fun ξ hξ hn => ?_
    have h₅ : f (-ξ) = 0 := hξ fun h => hn (by simpa only [mem_setOf_eq,norm_neg] using h)
    rw [reflected,h₅,map_zero]

/-- Reflection preserves every radially weighted norm. -/
theorem reflected_norm (hf : Annular f) (m : ℕ) :
    spectralNorm (radialPower m (reflected f)) = spectralNorm (radialPower m f) := by
  have h₁ := Measure.measurePreserving_neg (volume : Measure Space)
  rw [spectralNorm,spectralNorm,← eLpNorm_comp_measurePreserving
    (radialPower_aestronglyMeasurable hf.memLp.1 m) h₁]
  refine eLpNorm_congr_norm_ae (.of_forall fun ξ => ?_)
  rw [Function.comp_apply,radialPower_norm,radialPower_norm,norm_neg,reflected,RCLike.norm_conj]

theorem unit_reflect {ξ : Space} (h : ξ ≠ 0) : unit (-ξ) = -unit ξ := by
  refine Subtype.ext ?_
  change (unit (-ξ)).val = -(unit ξ).val
  rw [unit_apply (neg_ne_zero.mpr h),unit_apply h,norm_neg,smul_neg]

end Data

/-- The half-wave of the reflected phase is the conjugate of the half-wave of the reflected
datum. -/
theorem halfWave_reflect {M : Type*} {u v : ℝ × M × Sphere → ℝ} {p : ℝ × M}
    (h : ∀ θ, u (p.1,p.2,θ) = -v (p.1,p.2,-θ)) (f : Space → ℂ) :
    halfWave v f p = conj (halfWave u (reflected f) p) := by
  let F : Space → ℂ := fun ξ => if ξ = 0 then 0 else
    Complex.exp (Complex.I * (‖ξ‖:ℂ) * (v (p.1,p.2,unit ξ) : ℂ)) * f ξ
  let G : Space → ℂ := fun ξ => if ξ = 0 then 0 else
    Complex.exp (Complex.I * (‖ξ‖:ℂ) * (u (p.1,p.2,unit ξ) : ℂ)) * reflected f ξ
  change ∫ ξ, F ξ = conj (∫ ξ, G ξ)
  rw [← integral_conj,← integral_neg_eq_self F]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  by_cases hξ : ξ = 0
  · simp only [F,G,hξ,neg_zero,if_true,map_zero]
  · simp only [F,G,if_neg hξ,if_neg (neg_ne_zero.mpr hξ),norm_neg,unit_reflect hξ,h,reflected,
      map_mul,Complex.conj_conj,← Complex.exp_conj,Complex.conj_I,Complex.conj_ofReal,
      Complex.ofReal_neg,map_neg]
    congr 2
    ring

section Slab

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (D : NormalSlab J E M) {v : ℝ × M → ℂ} {p : ℝ × M}

/-- The real linear conjugation of ℂ. -/
def conjugation : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap

theorem conjugation_apply (z : ℂ) : conjugation z = conj z := rfl

theorem box_conj (hv : Regular E J 2 v) (hp : p.1 ∈ J.carrier) :
    box D (fun q => conj (v q)) p = conj (box D v p) :=
  box_linear D hv conjugation hp

omit [FiniteDimensional ℝ E] in
theorem diff_conj (hv : Regular E J 1 v) (hp : p.1 ∈ J.carrier) :
    diff (E := E) J (fun q => conj (v q)) p = conjugation.comp (diff (E := E) J v p) :=
  (conjugation.hasFDerivAt.comp_hasFDerivWithinAt _
    (regular_differentiable hv hp).hasFDerivWithinAt).fderivWithin
      (side_unique J E _ ⟨hp,mem_univ _⟩)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
variable {D} in
/-- Conjugation preserves the observer length. -/
theorem covLength_conj (hp : p.1 ∈ J.carrier) (Z : ℝ × E →L[ℝ] ℂ) :
    covLength D p (conjugation.comp Z) = covLength D p Z := by
  obtain ⟨c,hc⟩ := exists_slice_frame D hp
  refine (sq_eq_sq₀ (covLength_nonneg D p _) (covLength_nonneg D p _)).mp ?_
  rw [covLength_frame hp hc,covLength_frame hp hc]
  simp only [ContinuousLinearMap.comp_apply,conjugation_apply,RCLike.norm_conj]

end Slab

end Curvature.Aggregation.AssembledError
