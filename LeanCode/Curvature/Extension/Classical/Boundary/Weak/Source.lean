import Curvature.Extension.Classical.Interior.Map
import Curvature.Extension.Radial.RayTests
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Smoothness of the classical linearized source

The global identity between the selected source and the linearized
constraints permits use of this smooth representative in Proposition
42.9. The ordered derivatives in the formula are actual partials.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Matrix.Norms.Frobenius

namespace Curvature.Extension.Classical.Boundary

theorem localLinear_smooth {V U : X → Sym} (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (localLinear (matrixField V) (matrixField U)) := by
  have ha (i j) : ContDiff ℝ ∞ (fun x ↦ matrixField V x i j) :=
    (matrixCoord i j).contDiff.comp (Interior.matrix_smooth hV)
  have hb (i j) : ContDiff ℝ ∞ (fun x ↦ matrixField U x i j) :=
    (matrixCoord i j).contDiff.comp (Interior.matrix_smooth hU)
  unfold localLinear
  apply WithLp.contDiff_toLp.comp
  apply ContDiff.prodMk
  · exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (Radial.partial₁_smooth (Radial.partial₁_smooth (ha i j) j) i).sub
        (Radial.partial₁_smooth (Radial.partial₁_smooth (ha j j) i) i)
  · apply (contDiff_piLp 2).mpr
    intro j
    exact ContDiff.sum (s := Finset.univ) fun i _ ↦ Radial.partial₁_smooth (hb i j) i

variable {Ω : Weighted.Region} {g k : X → Matrix3}

/-- Christoffel symbols and the inverse matrix are evaluated only on
the open positive-metric domain. -/
theorem inverse_smooth (hg : ContDiffOn ℝ ∞ g Ω) (hp : Positive g Ω) :
    ContDiffOn ℝ ∞ (fun x ↦ (g x)⁻¹) Ω :=
  (Weighted.matrix_inverse Ω.isOpen (by simp) hg (fun x hx ↦ (hp x hx).det_pos.ne')).1

theorem scalarCurvature_smooth (hg : ContDiffOn ℝ ∞ g Ω) (hp : Positive g Ω) :
    ContDiffOn ℝ ∞ (scalarCurvature Radial.partial₁ g) Ω := by
  have hi := inverse_smooth hg hp
  have hc := christoffel_smooth hg hp
  unfold scalarCurvature
  refine ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun j _ ↦
    (coord_smooth hi l j).mul (ContDiffOn.add ?_ ?_)
  · exact ContDiffOn.sum fun i _ ↦ (partial_smooth (hc i j l) i).sub (partial_smooth (hc i i l) j)
  · exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun a _ ↦
      ((hc i i a).mul (hc a j l)).sub ((hc i j a).mul (hc a i l))

theorem normKsq_smooth (hg : ContDiffOn ℝ ∞ g Ω) (hk : ContDiffOn ℝ ∞ k Ω)
    (hp : Positive g Ω) : ContDiffOn ℝ ∞ (normKsq g k) Ω := by
  have hi := inverse_smooth hg hp
  unfold normKsq
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun j _ ↦
    ContDiffOn.sum fun b _ ↦ (((coord_smooth hi i a).mul (coord_smooth hi j b)).mul
      (coord_smooth hk i j)).mul (coord_smooth hk a b)

theorem divergence_smooth (hg : ContDiffOn ℝ ∞ g Ω) (hk : ContDiffOn ℝ ∞ k Ω)
    (hp : Positive g Ω) : ContDiffOn ℝ ∞ (divergence Radial.partial₁ g k) Ω := by
  have hi := inverse_smooth hg hp
  have hc := christoffel_smooth hg hp
  unfold divergence
  apply (contDiffOn_piLp 2).mpr
  intro j
  dsimp only [WithLp.ofLp_toLp]
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun l _ ↦
    (coord_smooth hi i l).mul ((partial_smooth (coord_smooth hk l j) i).sub ?_)
  exact ContDiffOn.sum fun a _ ↦
    ((hc a i l).mul (coord_smooth hk a j)).add ((hc a i j).mul (coord_smooth hk l a))

theorem constraint_smooth (hg : ContDiffOn ℝ ∞ g Ω) (hk : ContDiffOn ℝ ∞ k Ω)
    (hp : Positive g Ω) : ContDiffOn ℝ ∞ (fun x ↦ WithLp.toLp 2
      (scalarCurvature Radial.partial₁ g x - normKsq g k x, divergence Radial.partial₁ g k x)) Ω :=
  WithLp.contDiff_toLp.comp_contDiffOn
    (((scalarCurvature_smooth hg hp).sub (normKsq_smooth hg hk hp)).prodMk
      (divergence_smooth hg hk hp))

end Curvature.Extension.Classical.Boundary
