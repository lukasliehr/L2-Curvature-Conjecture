import Curvature.Initial.EntireGraph.Basic
import Curvature.Initial.ScalarImplicit.Background
import Curvature.Parabolic.Graph.CoefficientMap.Directions

/-!
# Inversion on every vertical line

Lemma 45.14, `st:fd057-1:global-height`. The two affine tails supply
a segment bracketing each target level. The lower increment bound
gives uniqueness on the whole line, independently of the segment.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Initial.GlobalHeight
open Parabolic.Graph (Label Ambient Plane point pointMap point_norm_sq)
open RicciCoordinates (Mat)
open Sobolev (axis)

def direction (Q : Mat 3) := euclideanOperator Q (axis 2)

/-- The orientation of the horizontal basis does not enter the bounds. -/
structure Data (Q : Mat 3) (U : Ambient → ℝ) (δ : ℝ) : Prop where
  orthogonal : Qᵀ * Q = 1
  smooth : ContDiff ℝ ∞ U
  nonneg : 0 ≤ δ
  small : δ ≤ 1/4
  close : ∀ x, ‖fderiv ℝ U x - innerSL ℝ (direction Q)‖ ≤ δ
  exterior : ∀ x, 3/2 ≤ ‖x‖ → U x = ⟪x,direction Q⟫

variable (Q : Mat 3) (U : Ambient → ℝ)

def V (y : Plane) (z : ℝ) := U (euclideanOperator Q (point y z))

def height (w : Label) := Function.invFun (V Q U w.2) w.1

def Y (w : Label) := euclideanOperator Q (point w.2 (height Q U w))

def inverse (x : Ambient) : Label := (U x,EntireGraph.foot Q x)

def residual (p : Label × ℝ) := V Q U p.1.2 p.2 - p.1.1

theorem pure_vertical (z : ℝ) : point 0 z = z • axis (Fin.last 2) := by
  rw [← Parabolic.Graph.Coefficient.point_last]
  change pointMap (0,z) = z • pointMap (0,1)
  rw [← map_smul]
  simp

theorem norm_vertical (z : ℝ) : ‖point 0 z‖ = |z| := by
  rw [pure_vertical,norm_smul,Real.norm_eq_abs]
  simp [axis]

theorem norm_horizontal (y : Plane) : ‖point y 0‖ = ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [point_norm_sq]
  ring

theorem close_norm (x : Ambient) :
    ‖fderiv ℝ U x - innerSL ℝ (direction Q)‖ =
      ‖Sobolev.classicalGradient U x - direction Q‖ := by
  have he : fderiv ℝ U x = innerSL ℝ (Sobolev.classicalGradient U x) := by
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← Sobolev.sum_coord_axis v]
    rw [innerSL_apply_apply]
    conv_rhs => rw [← Sobolev.sum_coord_axis v]
    simp only [map_sum,map_smul,smul_eq_mul,inner_sum,real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => by
      simp [Sobolev.classicalGradient,axis,EuclideanSpace.inner_single_right]
  rw [he,← map_sub,innerSL_apply_norm]

namespace Data
variable {Q U} {δ : ℝ} (h : Data Q U δ)
include h

theorem error (x : Ambient) (v : Plane) (t : ℝ) :
    |fderiv ℝ U x (euclideanOperator Q (point v t)) - t| ≤ δ * ‖point v t‖ := by
  have he := (fderiv ℝ U x - innerSL ℝ (direction Q)).le_of_opNorm_le
    (h.close x) (euclideanOperator Q (point v t))
  rw [_root_.sub_apply,innerSL_apply_apply,real_inner_comm,
    Local.height_axis h.orthogonal (show euclideanOperator Q (axis 2) = direction Q from rfl),
    Real.norm_eq_abs,Local.norm_map h.orthogonal] at he
  exact he

theorem vertical (y : Plane) (z : ℝ) :
    HasDerivAt (V Q U y) (fderiv ℝ U (euclideanOperator Q (point y z))
      (euclideanOperator Q (point 0 1))) z := by
  have hd := pointMap.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z y).prodMk (hasDerivAt_id' z))
  exact (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
    ((euclideanOperator Q).hasFDerivAt.comp_hasDerivAt z hd)

theorem dz (y : Plane) (z : ℝ) : 3/4 ≤ deriv (V Q U y) z := by
  have he := h.error (euclideanOperator Q (point y z)) 0 1
  rw [norm_vertical,abs_one,mul_one] at he
  rw [(h.vertical y z).deriv]
  linarith [(abs_le.mp he).1,h.small]

theorem increment (y : Plane) {z z' : ℝ} (hz : z ≤ z') :
    3/4 * (z'-z) ≤ V Q U y z' - V Q U y z :=
  lower_increment (fun s => (h.vertical y s).differentiableAt) (h.dz y) hz

theorem strict (y : Plane) : StrictMono (V Q U y) := by
  intro z z' hz
  linarith [h.increment y hz.le]

theorem affine (y : Plane) (z : ℝ) (hr : 3/2 ≤ ‖point y z‖) : V Q U y z = z := by
  rw [V,h.exterior _ (by rwa [Local.norm_map h.orthogonal])]
  exact Local.height_axis h.orthogonal rfl y z

theorem tails (y : Plane) (z : ℝ) (hz : 3/2 ≤ |z|) : V Q U y z = z := by
  apply h.affine
  have he : |z| ≤ ‖point y z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs,point_norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact hz.trans he

theorem onto (y : Plane) : Function.Surjective (V Q U y) := by
  intro s
  let B := max (3/2:ℝ) |s|
  have hB : 3/2 ≤ B := le_max_left _ _
  have hs : s ∈ Icc (-B) B := abs_le.mp (le_max_right _ _)
  have hc : Continuous (V Q U y) :=
    continuous_iff_continuousAt.mpr fun z => (h.vertical y z).continuousAt
  have hm : s ∈ Icc (V Q U y (-B)) (V Q U y B) := by
    have hh := hB.trans (le_abs_self B)
    rw [h.tails y B hh,h.tails y (-B) (by rwa [abs_neg])]
    exact hs
  obtain ⟨z,_,he⟩ := intermediate_value_Icc (show -B ≤ B by linarith) hc.continuousOn hm
  exact ⟨z,he⟩

theorem level (w : Label) : V Q U w.2 (height Q U w) = w.1 :=
  Function.rightInverse_invFun (h.onto w.2) w.1

theorem root_iff (w : Label) (z : ℝ) : V Q U w.2 z = w.1 ↔ z = height Q U w :=
  ⟨fun hz => (h.strict w.2).injective (hz.trans (h.level w).symm),
   fun he => he.symm ▸ h.level w⟩

theorem horizontal (w : Label) (hy : 3/2 ≤ ‖w.2‖) : height Q U w = w.1 := by
  symm
  apply (h.root_iff _ _).mp
  apply h.affine
  refine hy.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [point_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem left : Function.LeftInverse (inverse Q U) (Y Q U) := by
  intro w
  exact Prod.ext (h.level w) (EntireGraph.foot_right h.orthogonal _ _)

theorem right : Function.RightInverse (inverse Q U) (Y Q U) := by
  intro x
  have he : V Q U (EntireGraph.foot Q x) (EntireGraph.height Q x) = U x := by
    rw [V,EntireGraph.project h.orthogonal]
  have h₀ := (h.root_iff (inverse Q U x) (EntireGraph.height Q x)).mp he
  rw [Y,← h₀]
  exact EntireGraph.project h.orthogonal x

end Data
end Curvature.Initial.GlobalHeight
