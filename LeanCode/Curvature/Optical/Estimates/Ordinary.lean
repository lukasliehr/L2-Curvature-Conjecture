import Curvature.Geometry.LocalInverse
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Calculus and integral facts for ordinary optical estimates

Part 11, `st:fd109-2:background`. The inverse has open source inside the
given domain. The triangle inequality also applies to infinite norms,
and the derivative hypotheses for integration by parts are local to the
other function's topological support.
-/

open Matrix MeasureTheory Set
open scoped ContDiff

namespace Curvature.Optical.Ordinary

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

theorem local_inverse [FiniteDimensional ℝ E] {f : E → F} {O : Set E}
    (hf : ContDiffOn ℝ ∞ f O) (hx : x ∈ interior O)
    (hi : Function.Bijective (fderiv ℝ f x)) : HasSmoothLocalInverse ℝ ∞ f O x := by
  let L := LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hi
  obtain ⟨e, he, hx', hs, hd, hd'⟩ :=
    smoothLocalInverse_of_linearEquiv isOpen_interior hx (hf.mono interior_subset)
      (by simp) (L := L) rfl
  exact ⟨e, he, hx', hs.trans interior_subset, hd, hd'⟩

theorem positive_functions {b : E → ℝ} (hb : ContDiffAt ℝ ∞ b x) (h : 0 < b x) :
    ContDiffAt ℝ ∞ (fun z => Real.sqrt (b z)) x ∧
      ContDiffAt ℝ ∞ (fun z => Real.log (b z)) x :=
  ⟨hb.sqrt h.ne', hb.log h.ne'⟩

theorem derivative_log {b : E → ℝ} {D : E →L[ℝ] ℝ}
    (hb : HasFDerivAt b D x) (h : 0 < b x) :
    HasFDerivAt (fun z => Real.log (b z)) ((b x)⁻¹ • D) x :=
  hb.log h.ne'

theorem det_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hs : A.IsSymm) (hq : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v)) : 0 ≤ A.det := by
  apply Matrix.PosSemidef.det_nonneg
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hs) (by simpa using hq)

theorem l2_triangle {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f + g) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ :=
  eLpNorm_add_le hf hg (by norm_num)

theorem by_parts {m : ℕ} {u φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (X : EuclideanSpace ℝ (Fin m))
    (hu : ∀ x ∈ tsupport φ, DifferentiableAt ℝ u x)
    (hφ : ∀ x ∈ tsupport u, DifferentiableAt ℝ φ x)
    (h : Integrable (fun x => u x * φ x))
    (h₁ : Integrable (fun x => fderiv ℝ u x X * φ x))
    (h₂ : Integrable (fun x => u x * fderiv ℝ φ x X)) :
    (∫ x, u x * fderiv ℝ φ x X) = - ∫ x, fderiv ℝ u x X * φ x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h hu hφ

end Curvature.Optical.Ordinary
