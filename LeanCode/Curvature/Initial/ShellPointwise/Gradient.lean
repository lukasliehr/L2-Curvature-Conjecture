import Curvature.Initial.ShellPointwise.Basic
import Curvature.Initial.ShellOuter.Fields
import Curvature.Initial.LapseCoefficients.Projection

/-!
# Graph integrands controlled by the exterior rows

The metric lower bound controls the Euclidean size of a
gradient. For a tangential gradient its pairing against itself
is still the original directional derivative. No choice of a
direction-dependent surface parametrization is differentiated.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ShellPointwise
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open Inversion (Seed)
open CapArea (frame)
open SelectedCartesian (da dN core core_open mem_outer)
open Bounds (GraphData Regular)
open RicciCoordinates (Mat form)
open Sobolev (axis classicalGradient)
open ShellOuter (Control)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


variable {C η : ℝ} {g k : Field} {u : Seed} {r : Regular g u}
    {w : Sphere} {x : Ambient}

open Cap.Outer (actual F)
open SelectedCartesian (da_smooth)

private theorem paired {B : ℝ} (hc : EntireGraph.Comparable (g x))
    (hf : Ambient →L[ℝ] ℝ) (v : Ambient) (hv : form (g x) v v = hf v)
    (hb : 0 ≤ B) (h : ∀ i, |hf (axis i)| ≤ B) :
    Continuity.length (g x) v ≤ 6 * B := by
  have he : |hf v| ≤ 3 * B * ‖v‖ := by
    conv_lhs => rw [← Sobolev.sum_coord_axis v,map_sum]
    simp only [map_smul,smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have hi (i : Fin 3) : |v i * hf (axis i)| ≤ ‖v‖ * B := by
      rw [abs_mul]
      exact mul_le_mul (PiLp.norm_apply_le v i) (h i) (abs_nonneg _) (norm_nonneg _)
    exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i).trans_eq (by simp; ring)
  have h₀ : 0 ≤ form (g x) v v :=
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (sq_nonneg ‖v‖)).trans (hc v).1
  have ht := LapseCoefficients.euclidean hc v
  have hs : Continuity.length (g x) v ^ 2 ≤ 6 * B * Continuity.length (g x) v := by
    refine le_trans (b := form (g x) v v) (Real.sq_sqrt h₀).le ?_
    rw [hv]
    exact (le_abs_self _).trans (he.trans ((mul_le_mul_of_nonneg_left ht
      (show 0 ≤ 3*B by positivity)).trans_eq (by ring)))
  by_contra! hgt
  exact hs.not_gt (by rw [sq]; exact mul_lt_mul_of_pos_right hgt (by linarith))

theorem grad_bound (r : Regular g u) (f : Ambient → ℝ) (hc : EntireGraph.Comparable (g x))
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ i, |fderiv ℝ f x (axis i)| ≤ B) :
    gradLength r f x ≤ 6*B :=
  paired hc _ _ (r.cartesian.gradient_pair (mem_univ x) f _) hb h

theorem tangential_bound (r : Regular g u) (w : Sphere) (f : Ambient → ℝ)
    (hc : EntireGraph.Comparable (g x)) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i, |fderiv ℝ f x (axis i)| ≤ B) :
    r.cartesian.length x (r.tangential w f x) ≤ 6*B := by
  let p := r.phase w
  let y := p.leafGrad f x
  have ht : r.cartesian.dot x y (p.N x) = 0 :=
    (p.mem_plane (mem_univ x) y).mp (p.project_mem (mem_univ x) _)
  have he : r.cartesian.dot x y y = fderiv ℝ f x y := by
    conv_lhs => arg 1; unfold y Double.Phase.leafGrad; rw [p.project_apply]
    rw [map_sub,_root_.sub_apply,map_smul,_root_.smul_apply,smul_eq_mul,
      r.cartesian.symmetric (mem_univ x) (p.N x) y,ht,mul_zero,sub_zero,
      r.cartesian.gradient_pair (mem_univ x)]
  exact paired hc _ y he hb h

variable (h : Control r k C η)
include h

theorem grad_le (w : Sphere) (x : Ambient) (hc : EntireGraph.Comparable (g x)) :
    gradLength r (r.a w) x ≤ 6 * ‖F (frame w) (actual g k u) x‖ := by
  refine grad_bound _ _ hc (norm_nonneg _) fun i => ?_
  change |classicalGradient (r.a w) x i| ≤ _
  rw [← h.F_a]
  exact PiLp.norm_apply_le (F (frame w) (actual g k u) x) _

theorem dPa_le (w : Sphere) (x : Ambient) (hc : EntireGraph.Comparable (g x)) :
    dPa r w x ≤ 12 * ‖F (frame w) (actual g k u) x‖ := by
  let B := ‖F (frame w) (actual g k u) x‖
  have hb : 0 ≤ B := norm_nonneg _
  have he (i : Fin 2) :
      r.cartesian.length x (r.tangential w (fun y => da r w y i) x) ≤ 6*B := by
    refine tangential_bound r w _ hc hb fun j => ?_
    rw [ShellOuter.Control.project_gradient (da_smooth r w),← h.F_da]
    exact PiLp.norm_apply_le (F (frame w) (actual g k u) x) _
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (Real.sqrt_nonneg _) (he i) 2).trans ?_
  change ∑ _ : Fin 2, (6*B)^2 ≤ (12*B)^2
  simp
  nlinarith [sq_nonneg B]

end Curvature.Initial.ShellPointwise
