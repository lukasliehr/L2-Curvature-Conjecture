import Curvature.Initial.ConnectionTrace.Shape

/-! # The resolved second form and the Cartesian Hessian -/

open Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Real
noncomputable section

namespace Curvature.Initial.ConnectionTrace

open Parabolic.Graph
open RicciCoordinates (Mat form grad)
open Sobolev (axis Domain)
open SpatialBounds (partialLength gammaChange gammaConnection induced Bγ)

variable {g : Field} {f : Label → ℝ} {w : Label}

theorem resolved {J : Set ℝ} (hf : SpatialRegular J f) (hw : w ∈ strip J)
    (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef) (i j : Fin 2) :
    hessian f w i j = -weight g f w * theta g f w i j -
      C (g (Φ f w)) (grad g (Φ f w)) (slope f w) i j := by
  rw [hf.theta_of_metric hg hp hw]
  have hw' : weight g f w ≠ 0 := (W_pos (hp _) _).ne'
  field_simp
  ring

theorem C_bound (hp : ∀ x, (g x).PosDef) (h : EntireGraph.Comparable (g (Φ f w)))
    (hs : ‖slope f w‖ ≤ 1) (i j : Fin 2) :
    |C (g (Φ f w)) (grad g (Φ f w)) (slope f w) i j| ≤ 1296 * partialLength g (Φ f w) := by
  let x := Φ f w
  let p := slope f w
  let A := partialLength g x
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  have hx (l a) : |X p l a| ≤ 2 := (PiLp.norm_apply_le _ _).trans (X_le hs _)
  have he (k a b : Fin 3) : |RicciCoordinates.Γ g k a b x * X p i a * X p j b| ≤ 9*A*2*2 := by
    have hu : |RicciCoordinates.Γ g k a b x| ≤ 9*A := by
      refine (Γ_bound g x (hp x) (fun v => (h v).1) k a b).trans_eq ?_
      unfold A partialLength
      norm_num
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hu (hx _ _) (abs_nonneg _) (by positivity))
      (hx _ _) (abs_nonneg _) (by positivity)
  let v := connection (g x) (grad g x) (X p i) (X p j)
  have hv (k) : |v k| ≤ 324*A := by
    refine (sum_bound fun a => sum_bound (he k a)).trans_eq ?_
    push_cast; ring
  have hv' : ‖v‖ ≤ 648*A := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (square_sum hv).trans ?_
    push_cast; nlinarith [sq_nonneg A]
  have hq : ‖q p‖ ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [q,point_norm_sq,norm_neg]
    change ‖p‖ ≤ 1 at hs
    nlinarith [norm_nonneg p]
  exact (abs_real_inner_le_norm (q p) v).trans
    ((mul_le_mul hq hv' (norm_nonneg _) (by norm_num)).trans_eq (by unfold A x; ring))

def size (g : Field) (f : Label → ℝ) (w : Label) := shape g f w + partialLength g (Φ f w)

theorem nonneg (g : Field) (f : Label → ℝ) (w : Label) : 0 ≤ size g f w :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem hessian_bound {J : Set ℝ} (hf : SpatialRegular J f) (hw : w ∈ strip J)
    (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef)
    (h : EntireGraph.Comparable (g (Φ f w))) (hs : ‖slope f w‖ ≤ 1) (i j : Fin 2) :
    |hessian f w i j| ≤ 1296 * size g f w := by
  rw [resolved hf hw hg hp]
  refine (abs_sub ..).trans ((add_le_add_right (C_bound hp h hs i j) _).trans ?_)
  rw [abs_mul,abs_neg,abs_of_pos (show 0 < weight g f w from W_pos (hp _) _)]
  have he := mul_le_mul (show weight g f w ≤ 2 from weight_le (hp _) h hs)
    (theta_bound hp h hs i j) (abs_nonneg _) (by norm_num)
  unfold size
  linarith [show 0 ≤ shape g f w from Real.sqrt_nonneg _]

end Curvature.Initial.ConnectionTrace
