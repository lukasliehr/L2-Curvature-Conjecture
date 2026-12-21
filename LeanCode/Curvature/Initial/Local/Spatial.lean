import Curvature.Parabolic.GraphSetting
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Spatial regularity of the graph normal

Definition 44.1 (`st:initial-local:notation`), spatial part. These
arguments take a single slice. The ambient metric may be any smooth
positive definite field, including ones with no flat exterior.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Graph

open RicciCoordinates (Mat form coord form_apply)
open Sobolev (axis)

def raised (g : Field) (f : Label → ℝ) (w : Label) :=
  euclideanOperator (g (Φ f w))⁻¹ (q (slope f w))

def squareWeight (g : Field) (f : Label → ℝ) (w : Label) :=
  form (g (Φ f w))⁻¹ (q (slope f w)) (q (slope f w))

theorem inverse_smooth {g : Field} (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef) :
    ContDiff ℝ ∞ (fun x => (g x)⁻¹) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse ℝ (hp x).isUnit.unit).comp x hg.contDiffAt

namespace SpatialRegular

variable {J : Set ℝ} {f : Label → ℝ} {t : ℝ} {g : Field}
    (h : SpatialRegular J f) (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef) (ht : t ∈ J)

include h ht

theorem contDiff_graph : ContDiff ℝ 1 (fun y => Φ f (t,y)) :=
  pointMap.contDiff.comp (contDiff_id.prodMk (h.contDiff_slice ht))

theorem contDiff_q : ContDiff ℝ 1 (fun y => q (slope f (t,y))) :=
  pointMap.contDiff.comp ((h.contDiff_slope ht).neg.prodMk contDiff_const)

include hg hp

theorem contDiff_inverse : ContDiff ℝ 1 (fun y => (g (Φ f (t,y)))⁻¹) :=
  ((inverse_smooth hg hp).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp (h.contDiff_graph ht)

theorem contDiff_raised : ContDiff ℝ 1 (fun y => raised g f (t,y)) := by
  apply (contDiff_piLp 2).mpr
  intro i
  change ContDiff ℝ 1 (fun y => ∑ j, (g (Φ f (t,y)))⁻¹ i j * q (slope f (t,y)) j)
  exact ContDiff.sum fun j _ =>
    ((coord i j).contDiff.comp (h.contDiff_inverse hg hp ht)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (h.contDiff_q ht))

theorem contDiff_squareWeight : ContDiff ℝ 1 (fun y => squareWeight g f (t,y)) := by
  simp only [squareWeight,form_apply]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ((coord i j).contDiff.comp (h.contDiff_inverse hg hp ht)).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (h.contDiff_q ht)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (h.contDiff_q ht)))

theorem contDiff_weight : ContDiff ℝ 1 (fun y => weight g f (t,y)) :=
  (h.contDiff_squareWeight hg hp ht).sqrt fun y =>
    (form_positive (hp (Φ f (t,y))).inv (q_ne (slope f (t,y)))).ne'

theorem contDiff_normal : ContDiff ℝ 1 (fun y => normal g f (t,y)) :=
  ((h.contDiff_weight hg hp ht).inv fun y =>
    (W_pos (hp (Φ f (t,y))) (slope f (t,y))).ne').smul (h.contDiff_raised hg hp ht)

end SpatialRegular
end Curvature.Parabolic.Graph
