import Curvature.Optical.AngularGeometry.Cuts
import Curvature.Optical.AngularGeometry.SlabSpace
import Curvature.Optical.PhaseSlab.AngularProducts
import Curvature.Optical.PhaseSlab.Expansion

/-!
# Slice gradients and angular derivatives in normal labels

For `st:a19-angular-symbol:weights`. The metric length on a slice is a norm. In normal labels the
slice gradient is the metric dual of the Euclidean differential, so it is linear in the
differential. For a jointly smooth function the lengths of the slice gradient and of the angular
differential at a fixed angle are continuous on every slice.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PhaseSlab

open Angular (Space Sphere ChartPlane planeAt identifyPlane)
open AngularGeometry AngularGeometry.NormalSlab
open ClosedData (coords)
open Dispersive (angularD angularD_apply)

section Length

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] {D : NormalSlab J E M}
    {p : ℝ × M}

theorem slice_nonneg (hp : p.1 ∈ J.carrier) (v : E) : 0 ≤ D.slice p v v := by
  by_cases h : v = 0
  · rw [h,map_zero]
  · exact ((D.riemannian p.1 hp).positive p.2 v h).le

theorem length_smul (c : ℝ) (v : E) : D.length p (c • v) = |c| * D.length p v := by
  change √(D.slice p (c • v) (c • v)) = |c| * √(D.slice p v v)
  rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c),Real.sqrt_mul_self_eq_abs]

/-- The triangle inequality for the metric length of slice vectors. -/
theorem length_add_le (hp : p.1 ∈ J.carrier) (v w : E) :
    D.length p (v + w) ≤ D.length p v + D.length p w := by
  have h0 := slice_nonneg (D := D) hp
  have hs (v w : E) : D.slice p v w = D.slice p w v := (D.riemannian p.1 hp).symm p.2 v w
  have h1 : (D.slice p v w)^2 ≤ D.slice p v v * D.slice p w w :=
    LinearMap.BilinForm.apply_sq_le_of_symm (D.slice p).toBilinForm h0 ⟨hs⟩ v w
  have h2 : D.slice p v w ≤ √(D.slice p v v) * √(D.slice p w w) := by
    rw [← Real.sqrt_mul (h0 v)]
    exact Real.le_sqrt_of_sq_le h1
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
  change D.slice p (v + w) (v + w) ≤ (√(D.slice p v v) + √(D.slice p w w))^2
  rw [add_sq,Real.sq_sqrt (h0 v),Real.sq_sqrt (h0 w),map_add,map_add,add_apply,add_apply,hs w v]
  linarith

end Length

section Gradient

variable {J : Time.Domain} {D : NormalSlab J Space Space} {p : ℝ × Space} {t : ℝ}

/-- In normal labels the slice gradient is the metric dual of the Euclidean differential. -/
theorem grad_eq (f : ℝ × Space → ℝ) :
    D.grad p f = (D.slice p).inverse (fderiv ℝ (fun x => f (p.1,x)) p.2) := by
  rw [NormalSlab.grad,gradient,mvfderiv,mfderiv_eq_fderiv]
  rfl

theorem slice_continuous (ht : t ∈ J.carrier) : Continuous fun x => D.slice (t,x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h := D.smooth_h (chartAt Space x) (chart_mem_maximalAtlas x) t ht x (mem_chart_source _ x)
  have h1 : Slab.Germ J.carrier D.slice (t,x) :=
    h.congr (.of_forall fun z => coefficients_self (D.h z.1) x z.2)
  have h2 : ContinuousWithinAt D.slice (Slab.side J.carrier Space) (t,x) :=
    (h1.regular ⟨ht,mem_univ _⟩).continuousWithinAt
  exact (h2.comp (f := fun y : Space => (t,y)) (s := univ)
    (continuous_const.prodMk continuous_id).continuousWithinAt
      fun _ _ => ⟨ht,mem_univ _⟩).continuousAt univ_mem

/-- The length of the slice gradient of a smooth function is continuous on every slice. -/
theorem gradLength_continuous {f : ℝ × Space → ℝ} (hf : SmoothFunction J Space f)
    (ht : t ∈ J.carrier) : Continuous fun x => D.length (t,x) (D.grad (t,x) f) := by
  have h1 := slice_continuous (D := D) ht
  have h2 : Continuous fun x : Space => (D.slice (t,x)).inverse :=
    continuous_iff_continuousAt.mpr fun x =>
      ContinuousAt.comp (g := ContinuousLinearMap.inverse) (f := fun x => D.slice (t,x))
        ((slice_invertible (D := D) (p := (t,x)) ht).contDiffAt_map_inverse
          (n := 0)).continuousAt h1.continuousAt
  have h3 : ContDiff ℝ ∞ fun x => f (t,x) := (PositivePhase.slice_smooth hf ht).contDiff
  have h4 : Continuous fun x : Space => D.grad (t,x) f :=
    (h2.clm_apply (h3.continuous_fderiv (by simp))).congr fun x => (grad_eq f).symm
  exact ((h1.clm_apply h4).clm_apply h4).sqrt

end Gradient

section Joint

variable {J : Time.Domain} {E M G A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O} {f : ℝ × M → A → F} {θ : A}
    (hf : P.JointFunction f)
include hf

/-- A jointly smooth function is smooth on the slab at a fixed angle. -/
theorem joint_slab (hθ : θ ∈ O) : SmoothFunction J E fun p => f p θ :=
  (hf.comp (chart_mem_maximalAtlas θ) (PositivePhase.preferred_angle hθ)).regular
    (PositivePhase.preferred_angle hθ)

/-- A jointly smooth function is smooth in the angle at a fixed point of the slab. -/
theorem joint_angle {p : ℝ × M} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    ContMDiffAt 𝓘(ℝ,G) 𝓘(ℝ,F) ∞ (f p) θ := by
  let ψ := chartAt G θ
  have hs := (hf.fibre hp hθ).smooth
  have hv := (hf.fibre hp hθ).value
  have hq : (coords (preferred p) p,ψ θ) ∈
      (P.optics (preferred_atlas (E := E) p) (chart_mem_maximalAtlas θ)).R :=
    P.mem_optics (preferred_atlas p) (chart_mem_maximalAtlas θ) hp (preferred_source p)
      (PositivePhase.preferred_angle hθ)
  have hd : ContDiffAt ℝ ∞ (fun ξ => PositivePhase.functionIn (preferred (E := E) p) ψ f
      (coords (preferred (E := E) p) p,ξ)) (ψ θ) := by
    have hc := (hs _ hq).comp (ψ θ) (t := (P.optics (preferred_atlas (E := E) p)
      (chart_mem_maximalAtlas θ)).R) (s := ψ.target ∩ ψ.symm ⁻¹' O)
        (contDiffWithinAt_const.prodMk contDiffWithinAt_id) fun ξ hξ => ⟨hq.1,hξ⟩
    exact hc.contDiffAt ((P.open_angles ψ).mem_nhds hq.2)
  refine (hd.contMDiffAt.comp θ (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas θ)
    (mem_chart_source G θ))).congr_of_eventuallyEq ?_
  filter_upwards [(ψ.open_source.inter P.isOpen).mem_nhds (PositivePhase.preferred_angle hθ)]
    with ν hν
  exact hv ν hν

end Joint

section Angular

variable {J : Time.Domain} {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : NormalSlab J E M}
    {P : PositivePhase D ChartPlane (univ : Set Sphere)} {f : ℝ × M → Sphere → F}

/-- The angular differential of a jointly smooth function at a fixed angle is continuous on the
slab. -/
theorem angularD_continuousOn (hf : P.JointFunction f) (θ : Sphere) :
    ContinuousOn (fun p => angularD (f p) θ) (space J M) := by
  refine continuousOn_clm_apply.mpr fun e => ?_
  obtain ⟨u,rfl⟩ := (identifyPlane θ).surjective e
  have h := (PositivePhase.Scalar.angular (f := f) (fun θ' hθ' =>
    hf.comp (chart_mem_maximalAtlas θ) hθ') (PositivePhase.preferred_angle (mem_univ θ))
      u).regular (PositivePhase.preferred_angle (mem_univ θ))
  exact (smooth_continuousOn h).congr fun p _ => angularD_apply (f p) θ u

theorem angularD_continuous (hf : P.JointFunction f) {t : ℝ} (ht : t ∈ J.carrier) (θ : Sphere) :
    Continuous fun x => angularD (f (t,x)) θ :=
  (angularD_continuousOn hf θ).comp_continuous (continuous_const.prodMk continuous_id)
    fun _ => ⟨ht,mem_univ _⟩

end Angular
end Curvature.Optical.PhaseSlab
