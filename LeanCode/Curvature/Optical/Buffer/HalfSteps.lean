import Curvature.Optical.Buffer.StartMeasure

/-!
# Three increments along the displacement

For `st:a19-half-sector:scalar`. A scalar family is followed along the path of `st:sector:shift` at
the angle `Γ(h)`, then the angle is changed to ω at the endpoint, and finally the second label is
restored on one section of ω. Each increment is bounded in `L²` over the starting points and the
averaging parameter by `h^{3/2}` times the bound of the tangential and angular derivatives.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt roundAngle)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open Initial.Cap.Outer (lift)
open Initial.Coercivity (radial)
open Metric (closedBall)
open NormalizedPhase (AngularBasis)
open Parabolic (spatialDeriv)
open PhaseSlab (sectionArea face)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₁" => (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))

section Norms

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem norm_sq {F : Type*} [NormedAddCommGroup F] (g : X → F) :
    eLpNorm g 2 μ^2 = ∫⁻ x, ‖g x‖ₑ^2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := g) (μ := μ) (p := 2) two_ne_zero

theorem norm_le_of_sq {g : X → ℝ} {A : ℝ} (h : ∫⁻ x, ‖g x‖ₑ^2 ∂μ ≤ ENNReal.ofReal A^2) :
    eLpNorm g 2 μ ≤ ENNReal.ofReal A := by
  rwa [← norm_sq,ENNReal.pow_le_pow_left_iff two_ne_zero] at h

/-- The Cauchy--Schwarz inequality against the constant function. -/
theorem lintegral_sq_le {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) :
    (∫⁻ x, g x ∂μ)^2 ≤ μ univ * ∫⁻ x, g x^2 ∂μ := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (aemeasurable_const (b := (1:ℝ≥0∞))) hg
  simp only [Pi.mul_apply,one_mul,ENNReal.one_rpow,lintegral_one] at h1
  have h2 (x : ℝ≥0∞) : (x^(1/2:ℝ))^2 = x := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  refine (pow_le_pow_left' h1 2).trans_eq ?_
  rw [mul_pow,h2,h2]
  norm_num

/-- The squared increment of a C¹ function on a compact interval. -/
theorem increment_sq_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {b r : ℝ} (hr : r ∈ Icc 0 b) :
    ‖φ r - φ 0‖ₑ^2 ≤ ENNReal.ofReal b * ∫⁻ s in Icc 0 b, ‖deriv φ s‖ₑ^2 := by
  have h1 : ‖φ r - φ 0‖ₑ ≤ ∫⁻ s in Icc 0 b, ‖deriv φ s‖ₑ :=
    (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hφ.contDiffOn hr.1).trans
      (lintegral_mono_set (Icc_subset_Icc_right hr.2))
  refine (pow_le_pow_left' h1 2).trans ((lintegral_sq_le
    (measurable_deriv φ).enorm.aemeasurable).trans_eq ?_)
  rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]

end Norms

/-- A scalar family on the slab which is Borel at each fixed angle and continuously differentiable
in the position and the angle at each fixed time. -/
structure SlabScalar (S : ℝ) (f : ℝ × Space → Sphere → ℝ) : Prop where
  borel : ∀ θ, Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict fun p => f p θ)
  smooth : ∀ t ∈ Icc (0:ℝ) S, ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) 1
    fun z : Space × Sphere => f (t,z.1) z.2

/-- The spatial differential at a fixed angle. -/
def spatialD (f : ℝ × Space → Sphere → ℝ) (α : Sphere) (p : ℝ × Space) : Space →L[ℝ] ℝ :=
  fderiv ℝ (fun x => f (p.1,x) α) p.2

/-- A Borel function on the slab along a continuous map to the slab. -/
theorem slab_along {S : ℝ} {W : Type*} [MeasurableSpace W] {g : ℝ × Space → W}
    (hg : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict g)) {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {τ : X → Icc (0:ℝ) S}
    {x : X → Space} (hτ : Continuous τ) (hx : Continuous x) :
    Measurable fun z => g ((τ z).val,x z) := by
  have h1 : Measurable fun z => (⟨((τ z).val,x z),(τ z).2,mem_univ _⟩ :
      (Icc (0:ℝ) S ×ˢ (univ : Set Space) : Set _)) :=
    (((continuous_subtype_val.comp hτ).prodMk hx).subtype_mk _).measurable
  exact hg.comp h1

namespace SlabScalar

variable {S : ℝ} {f : ℝ × Space → Sphere → ℝ} (hf : SlabScalar S f)
include hf

theorem slice_smooth {t : ℝ} (ht : t ∈ Icc 0 S) (α : Sphere) : ContDiff ℝ 1 fun x => f (t,x) α :=
  ((hf.smooth t ht).comp (contMDiff_id.prodMk contMDiff_const)).contDiff

variable (hS : 0 ≤ S)
include hS

theorem global_borel (α : Sphere) : Measurable fun p => f (slabMap S p) α :=
  slabMap_measurable hS (hf.borel α)

theorem spatial_borel (α : Sphere) : Measurable fun p => spatialD f α (slabMap S p) := by
  have h1 (w : Space) : Measurable fun p => spatialD f α (slabMap S p) w := by
    refine measurable_slope (g := fun s p => f (slabMap S (p.1,p.2 + s • w)) α) (fun s =>
      (hf.global_borel hS α).comp (measurable_fst.prodMk (measurable_snd.add_const _))) fun p => ?_
    have h1 := ((hf.slice_smooth (slabMap_mem hS p).1 α).differentiable one_ne_zero
      p.2).hasFDerivAt
    exact h1.hasLineDerivAt w
  have h2 (p : ℝ × Space) : spatialD f α (slabMap S p) =
      ∑ j, spatialD f α (slabMap S p) (EuclideanSpace.single j 1) •
        (EuclideanSpace.proj j : Space →L[ℝ] ℝ) := by
    refine ContinuousLinearMap.ext fun w => ?_
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w]
    simp only [map_sum,map_smul,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,
      smul_eq_mul,sum_apply,smul_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [funext h2]
  exact Finset.measurable_sum _ fun j _ => (h1 _).smul_const _

theorem angular_borel (α : Sphere) : Measurable fun p => ‖angularD (f (slabMap S p)) α‖ₑ := by
  let a := PhaseSlab.planeBasis α
  have h1 (e : planeAt α) : Measurable fun p => angularD (f (slabMap S p)) α e := by
    refine measurable_slope (g := fun s p => f (slabMap S p) (radial (α.val + s • e.val)))
      (fun s => hf.global_borel hS _) fun p => ?_
    have h2 := hf.smooth _ (slabMap_mem hS p).1
    have h3 := (lift_differentiable h2 p.2 α).hasFDerivAt.hasLineDerivAt ((0:Space),e.val)
    have h4 := angularD_lift h2 p.2 α e
    rw [← h4] at h3
    refine HasDerivAt.congr_of_eventuallyEq h3 (.of_forall fun s => ?_)
    change _ = lift _ ((p.2,α.val) + s • ((0:Space),e.val))
    rw [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero]
    rfl
  have h2 : Continuous fun w : Fin 2 → ℝ => ‖∑ i, w i • innerSL ℝ (a i)‖ₑ := by fun_prop
  have h3 := h2.measurable.comp (measurable_pi_iff.mpr fun i => h1 (a i))
  refine Eq.subst (motive := Measurable) (funext fun p => ?_) h3
  rw [Function.comp_apply]
  congr 1
  ext1 e
  conv_rhs => rw [← a.sum_repr e]
  simp only [sum_apply,smul_apply,innerSL_apply_apply,map_sum,map_smul,a.repr_apply_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit hf hS in
theorem restrict_borel {W : Type*} [MeasurableSpace W] {g : ℝ × Space → W}
    (hg : Measurable fun p => g (slabMap S p)) :
    Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict g) := by
  have h1 : (Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict g =
      fun p => g (slabMap S p.val) := funext fun p => by
    rw [slabMap_eq p.2.1]
    rfl
  rw [h1]
  exact hg.comp measurable_subtype_coe

end SlabScalar
end Curvature.Optical.Buffer
