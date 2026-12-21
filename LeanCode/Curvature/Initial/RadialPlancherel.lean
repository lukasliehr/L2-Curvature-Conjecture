import Curvature.Initial.RadialPlancherel.HalfLine
import Curvature.Initial.RadialPlancherel.Linearity
import Curvature.Initial.ScalarAssembly.Polar

/-!
# Radial Plancherel with the scalar assembly convention

Lemma 30.16, `st:coarea:radial-plancherel`. In the multiplier-one
case the stronger L² exceptional-set convention leaves the angular
integral of Definition 63.3 unchanged at every spatial point.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.RadialPlancherel
open Angular (Sphere Space σ)
open Atoms.FourierScale (kernel)
open Bounds (D Bounded)
open Inversion (Seed)
open Coarea.Polar (radial)
open ScalarAssembly (ray rayKernel rayMass)

theorem input_one (f : Space → ℂ) {ξ : Space} (hξ : ξ ≠ 0) : input 1 f ξ = f ξ := by
  have he : extend 1 ‖ξ‖ = 1 :=
    (extension (f := 1) measurable_const).2.1 ⟨‖ξ‖,norm_pos_iff.mpr hξ⟩
  rw [input,he,one_mul]

theorem of_ball (h : D) {f : Space → ℂ} (hf : Measurable f) (he : f =ᵐ[volume] h.val) :
    Data 1 f := by
  have ha : input 1 f =ᵐ[volume] h.val :=
    EventuallyEq.trans ((Measure.ae_ne volume (0:Space)).mono fun _ hξ => input_one f hξ) he
  refine ⟨measurable_const,hf,(Bounds.integrable h).congr ha.symm,?_⟩
  refine MemLp.of_le_mul (c := ScalarAssembly.radius h) (Lp.memLp h.val)
    (weighted_measurable measurable_const hf).aestronglyMeasurable ?_
  filter_upwards [ha,ScalarAssembly.support h] with ξ hξ hs
  rw [weighted,hξ,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
  rcases le_or_gt ‖ξ‖ (ScalarAssembly.radius h) with hle|hlt
  · exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  rw [hs hlt,norm_zero,mul_zero,mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem profile_ray (h : D) {f : Space → ℂ} (hf : Measurable f) (he : f =ᵐ[volume] h.val) :
    ∀ᵐ w ∂σ, ∀ (v : Seed) (b : Space × Sphere → E) (x : Space),
      ray v b f x w = profile 1 f w (v (x,w)) • b (x,w) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  filter_upwards [(of_ball h hf he).good,
    ScalarAssembly.finite_rays hf ((Bounds.integrable h).congr he.symm)] with w hw hm
  intro v b x
  rw [ray,if_pos hm,profile_apply hw,← integral_smul_const]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
  have hp : 0 < r := hr
  have hz : r • w.val ≠ 0 := by
    rw [← norm_pos_iff,norm_smul,Real.norm_of_nonneg hp.le,norm_eq_of_mem_sphere,mul_one]
    exact hp
  rw [ScalarAssembly.rayKernel_eq v b f x w hp,φ,input_one f hz,kernel,Complex.ofReal_mul,
    mul_comm _ Complex.I,mul_assoc Complex.I,← Complex.coe_smul,smul_smul,Complex.real_smul]
  congr 1
  ring

variable [MeasurableSpace E] [BorelSpace E]

theorem operator (h : D) {f : Space → ℂ} (hf : Measurable f) (he : f =ᵐ[volume] h.val)
    {v : Seed} {b : Space × Sphere → E} (hv : Measurable v) (hb : Bounded b) (x : Space) :
    Bounds.operator hv hb h x =
      Differentiate.normalization • ∫ w, profile 1 f w (v (x,w)) • b (x,w) ∂σ := by
  rw [← ScalarAssembly.polar_eq hv hb hf h he]
  exact congrArg (Differentiate.normalization • ·) (integral_congr_ae
    ((profile_ray (E := E) h hf he).mono fun _ ha => ha v b x))

end Curvature.Initial.RadialPlancherel
