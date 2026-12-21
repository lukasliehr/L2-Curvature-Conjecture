import Curvature.Parabolic.Background.Calculus
import Curvature.Sobolev.Fourier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Differentiation for the heat calculus

Item (6f) of `st:heat-a:background`. A bounded real bilinear form
represents each component of the complex first-linear pairing.
-/

open MeasureTheory Set
open scoped ContDiff NNReal RightActions
noncomputable section

namespace Curvature.Heat.Background

section Frechet

variable {𝕜 D E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup D] [NormedSpace 𝕜 D] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {x : D} {n : ℕ∞ω}

theorem linear (L : D →L[𝕜] E) (x : D) : HasFDerivAt L L x := L.hasFDerivAt

theorem add_sub {f g : D → E} {f' g' : D →L[𝕜] E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (f + g) (f' + g') x ∧ HasFDerivAt (f - g) (f' - g') x :=
  ⟨hf.add hg,hf.sub hg⟩

theorem bilinear (B : E →L[𝕜] F →L[𝕜] G) {f : D → E} {g : D → F}
    {f' : D →L[𝕜] E} {g' : D →L[𝕜] F} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) :
    ∃ L : D →L[𝕜] G, HasFDerivAt (fun y => B (f y) (g y)) L x ∧
      ∀ v, L v = B (f' v) (g x) + B (f x) (g' v) :=
  ⟨_,B.hasFDerivAt_of_bilinear hf hg,fun _ => add_comm _ _⟩

theorem chain {f : D → E} {g : E → F} {f' : D →L[𝕜] E} {g' : E →L[𝕜] F}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' (f x)) :
    HasFDerivAt (g ∘ f) (g'.comp f') x := hg.comp x hf

theorem smooth_chain {f : D → E} {g : E → F} (hf : ContDiff 𝕜 n f) (hg : ContDiff 𝕜 n g) :
    ContDiff 𝕜 n (g ∘ f) := hg.comp hf

variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

theorem product {f g : D → A} {f' g' : D →L[𝕜] A} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) :
    HasFDerivAt (f * g) (f x • g' + f' <• g x) x := hf.mul' hg

theorem smooth_product {f g : D → A} (hf : ContDiff 𝕜 n f) (hg : ContDiff 𝕜 n g) :
    ContDiff 𝕜 n (f * g) := hf.mul hg

end Frechet

section Components

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

def component (L : ℂ →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E ℂ ℝ L).comp
    (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := E)).toContinuousLinearMap.flip

theorem pairing_components (u v : E) :
    component Complex.reCLM u v = (Sobolev.pairing ℂ u v).re ∧
    component Complex.imCLM u v = (Sobolev.pairing ℂ u v).im := ⟨rfl,rfl⟩

end Components

section Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {f v : ℝ → E}

theorem integral_of_le [CompleteSpace E] (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (v t) t) (hi : IntervalIntegrable v volume a b) :
    (∫ t in a..b, v t) = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi

theorem integral_oriented [CompleteSpace E] (hd : ∀ t ∈ uIcc a b, HasDerivAt f (v t) t)
    (hi : IntervalIntegrable v volume a b) : (∫ t in a..b, v t) = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi

omit [NormedSpace ℝ E] in
theorem integrable_continuous (hv : ContinuousOn v (uIcc a b)) :
    IntervalIntegrable v volume a b := hv.intervalIntegrable

theorem lipschitz {S : Set ℝ} {K : ℝ≥0} (hs : Convex ℝ S)
    (hd : ∀ t ∈ S, DifferentiableAt ℝ f t) (hb : ∀ t ∈ S, ‖deriv f t‖₊ ≤ K) :
    LipschitzOnWith K f S := hs.lipschitzOnWith_of_nnnorm_deriv_le hd hb

end Interval

theorem transition :
    ContDiff ℝ ∞ Real.smoothTransition ∧ Monotone Real.smoothTransition ∧
    ∀ x, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 ∧
      (x ≤ 0 → Real.smoothTransition x = 0) ∧ (1 ≤ x → Real.smoothTransition x = 1) :=
  ⟨Parabolic.smooth_transition.1,Real.smoothTransition.monotone,Parabolic.smooth_transition.2⟩

theorem elementary :
    (∀ x, HasDerivAt Real.exp (Real.exp x) x) ∧
    (∀ x : ℝ, x ≠ 0 → HasDerivAt Real.log x⁻¹ x) ∧ Continuous Real.sqrt :=
  ⟨Real.hasDerivAt_exp,fun _ hx => Real.hasDerivAt_log hx,Real.continuous_sqrt⟩

end Curvature.Heat.Background
