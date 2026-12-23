import Curvature.Optical.MassiveShear.Differentiation.Translate
import Curvature.Sobolev.SchwartzCoordinates
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Smooth representatives of smooth translation orbits

For `st:a19-massive-shear:differentiation`. When the translates of a square integrable class depend
smoothly on the displacement, the class has a smooth representative, and every derivative of the
orbit is represented by the classical derivative. The value at a point is a bounded functional of
the orbit and of its second derivatives, so smooth parameters and continuous paths are carried
along.
-/

open Filter MeasureTheory FourierTransform Set
open scoped ENNReal Real Topology ContDiff
noncomputable section

namespace Curvature.Optical.MassiveShear.Differentiation

open Sharp (X)
open Sobolev (L2Class Hs kernel axis)

variable {J Q W : Type} [TopologicalSpace J] [CompactSpace J] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- A smooth family of paths of classes that is equivariant under translations. -/
structure Orbit (O : Set Q) (U : Q × X → C(J,L2Class 2 W)) : Prop where
  smooth : ContDiffOn ℝ ∞ U (O ×ˢ univ)
  action : ∀ q ∈ O, ∀ a t, U (q,a) t = translate a (U (q,0) t)

/-- The derivative of a family in a fixed direction. -/
def dir {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : P) (U : P → E) (p : P) : E := fderiv ℝ U p m

theorem line_deriv {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : P → C(J,E)} {A : Set P} (hA : IsOpen A) (hU : ContDiffOn ℝ ∞ U A)
    {p : P} (hp : p ∈ A) (m : P) (t : J) :
    HasDerivAt (fun s : ℝ => U (p + s • m) t) (dir m U p t) 0 := by
  have h := ((hU.contDiffAt (hA.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  exact (ContinuousMap.evalCLM ℝ t).hasFDerivAt.comp_hasDerivAt 0 (h.hasLineDerivAt m)

theorem near {A : Set Q} (hA : IsOpen A) {q : Q} (hq : q ∈ A) (m : Q) :
    ∀ᶠ s : ℝ in 𝓝 0, q + s • m ∈ A := by
  have hc : Continuous fun s : ℝ => q + s • m := by fun_prop
  exact hc.continuousAt.preimage_mem_nhds (hA.mem_nhds (by simpa using hq))

namespace Orbit

variable {O : Set Q} {U : Q × X → C(J,L2Class 2 W)}

theorem shift (h : Orbit O U) {q : Q} (hq : q ∈ O) (b a : X) (t : J) :
    U (q,b+a) t = translate a (U (q,b) t) := by
  rw [h.action q hq,h.action q hq b,translate_add]

theorem dir (h : Orbit O U) (hO : IsOpen O) (m : Q × X) : Orbit O (dir m U) where
  smooth := (h.smooth.fderiv_of_isOpen (hO.prod isOpen_univ) (by simp)).clm_apply contDiffOn_const
  action q hq a t := by
    have h₁ := line_deriv (hO.prod isOpen_univ) h.smooth (p := (q,a)) ⟨hq,mem_univ _⟩ m t
    have h₂ := line_deriv (hO.prod isOpen_univ) h.smooth (p := (q,(0 : X))) ⟨hq,mem_univ _⟩ m t
    have h₃ := ((translate (W := W) a).toContinuousLinearMap.restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt 0 h₂
    refine h₁.unique (h₃.congr_of_eventuallyEq ?_)
    filter_upwards [near hO hq m.1] with s hs
    change U (q + s • m.1,a + s • m.2) t = translate a (U (q + s • m.1,0 + s • m.2) t)
    rw [zero_add,add_comm a,h.shift hs]

variable [CompleteSpace W]

/-- On the Fourier side a derivative in the displacement is the usual symbol. -/
theorem frequency (h : Orbit O U) (hO : IsOpen O) (i : Fin 2) {p : Q × X} (hp : p.1 ∈ O) (t : J) :
    (𝓕 (Differentiation.dir (0,axis i) U p t) : L2Class 2 W) =ᵐ[volume] fun ξ =>
      (2 * π * Complex.I * ξ i) • (𝓕 (U p t) : L2Class 2 W) ξ := by
  let L : L2Class 2 W →L[ℝ] L2Class 2 W :=
    (Lp.fourierTransformₗᵢ X W).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have h₁ := L.hasFDerivAt.comp_hasDerivAt 0
    (line_deriv (hO.prod isOpen_univ) h.smooth (p := p) ⟨hp,mem_univ _⟩ (0,axis i) t)
  refine ae_derivative (φ := fun s ξ => kernel (2 * π) (s • axis i) ξ •
    (𝓕 (U p t) : L2Class 2 W) ξ) h₁ (.of_forall fun s => ?_) (.of_forall fun ξ => ?_)
  · have h₂ : U (p + s • ((0 : Q),axis i)) t = translate (s • axis i) (U p t) := by
      rw [← h.shift hp]
      congr 2
      ext <;> simp
    change (𝓕 (U (p + s • ((0 : Q),axis i)) t) : L2Class 2 W) =ᵐ[volume] _
    rw [h₂]
    exact fourier_translate _ _
  · have h₂ : HasDerivAt (fun s : ℝ => kernel (2 * π) (s • axis i) ξ) (2 * π * Complex.I * ξ i)
        0 := by
      have h₃ : HasDerivAt (fun s : ℝ => (↑(2 * π * (s * ξ i)) : ℂ) * Complex.I)
          (↑(2 * π * ξ i) * Complex.I) 0 := by
        have h₄ : HasDerivAt (fun s : ℝ => 2 * π * (s * ξ i)) (2 * π * ξ i) 0 := by
          simpa using ((hasDerivAt_id (0:ℝ)).mul_const (ξ i)).const_mul (2 * π)
        exact h₄.ofReal_comp.mul_const _
      have h₅ := h₃.cexp
      have h₆ : (fun s : ℝ => kernel (2 * π) (s • axis i) ξ) = fun s : ℝ =>
          Complex.exp (↑(2 * π * (s * ξ i)) * Complex.I) := by
        funext s
        rw [kernel,real_inner_smul_left,axis,EuclideanSpace.inner_single_left]
        simp
      rw [h₆]
      refine h₅.congr_deriv ?_
      simp only [zero_mul,mul_zero,Complex.ofReal_zero,Complex.exp_zero,one_mul]
      push_cast
      ring
    exact h₂.smul_const _

end Orbit

end Curvature.Optical.MassiveShear.Differentiation
