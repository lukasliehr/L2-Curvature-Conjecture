import Curvature.Optical.Massive.Besov.Frame
import Curvature.Optical.Massive.Continuous.Operators
import Curvature.Optical.Massive.Slice.Negative

/-!
# Differentiating the positive shift inverse in bulk

The fixed component formula equals the gradient of the area
inverse on each actual section. The uniform bounds for either
massive block thus follow from the common graph and the two
fixed-slice Fourier bounds, with no derivative estimate on the
time dependence.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Besov

open Sharp (X Cutoff project)
open Sobolev (L2Class Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice)
open Graph (Models read)
attribute [local instance] InnerProductSpace.complexToReal

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C₀ h η C K s c : ℝ} {D : Block W} (χ : Cutoff) (F : Family C₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

def areaR {P : Small C₀ h η} (M : Models D P C) (v : L2Class 2 W) :
    L2Class 2 (Gradient 2 W) :=
  read P (D.gradient₁ P.toPlane (M.inverse M.plus ((read P).symm v)))

theorem areaR_eq {P : Small C₀ h η} (M : Models D P C) (v : L2Class 2 W) :
    areaR M v = M.R₀ v := by
  rw [areaR,M.R₀_gradient,ContinuousLinearEquiv.apply_symm_apply]

/-- The joint representatives are the Borel representatives chosen for
their classes. The pointwise formula is asserted only almost everywhere
in time, without time derivative bounds. -/
structure Conclusion (M : ∀ t, Models D (F.slice t) C) (L : ℝ) (J : W →ₗᵢ[ℝ] V)
    (R : Bulk s W →L[ℂ] Bulk s (Gradient 2 W)) : Prop where
  slice_eq : ∀ u v, v = R u ↔ slice volume v =ᵐ[intervalMeasure s]
    fun t => areaR (M t) (slice volume u t)
  input : ∀ u : Bulk s W, StronglyMeasurable (slice volume u) ∧
    ∀ j, StronglyMeasurable (fun t => project χ j (slice volume u t))
  output : ∀ u, StronglyMeasurable (slice volume (R u)) ∧
    ∀ j, StronglyMeasurable (fun t => project χ j (slice volume (R u) t))
  l2 : ∀ u, ‖R u‖ ≤ L * ‖u‖
  fourier : ∀ u, Xq χ .two (R u) ≤ ENNReal.ofReal L * Xq χ .two u
  included : ∀ u, Xq χ .two (gradientInclusion J ∘ R u) ≤
    ENNReal.ofReal L * Xq χ .two (J ∘ u)

theorem operators (M : ∀ t, Models D (F.slice t) C) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hh : ∀ t, Half (M t).R₀ K) (J : W →ₗᵢ[ℝ] V) :
    ∃ R, Conclusion χ F M (total (4*C) K) J R := by
  have hs := ContinuousInverse.R₀ (ContinuousInverse.Coefficients.family F) hC M
  refine ⟨op hs,?_,measurable χ,fun u => measurable χ _,fun u => (estimate χ hs hK hh u).1,
    fun u => (estimate χ hs hK hh u).2,component_bound χ hs hK hh J⟩
  intro u v
  simp only [areaR_eq]
  exact op_iff hs u v

/-- Slice supply for the positive shift gradient at a common threshold. -/
def OnSlices (C₀ c C K : ℝ) (D : Block W) : Prop :=
  ∀ {h η : ℝ} (P : Small C₀ h η), h + η ≤ c → ∃ M : Models D P C, Half M.R₀ K

def OnFamilies (χ : Cutoff) (C₀ c C L : ℝ) (D : Block W) (J : W →ₗᵢ[ℝ] V) : Prop :=
  ∀ {h η s : ℝ} (F : Family C₀ h η s), h + η ≤ c →
    ∃ M : ∀ t, Models D (F.slice t) C, ∃ R, Conclusion χ F M L J R

theorem onFamilies (hC : 0 ≤ C) (hK : 0 ≤ K) (hh : OnSlices C₀ c C K D) (J : W →ₗᵢ[ℝ] V) :
    OnFamilies χ C₀ c C (total (4*C) K) D J := by
  intro _ _ _ F hs
  choose M hM using fun t => hh (F.slice t) hs
  exact ⟨M,operators χ F M hC hK hM J⟩

end Curvature.Optical.Massive.Besov
