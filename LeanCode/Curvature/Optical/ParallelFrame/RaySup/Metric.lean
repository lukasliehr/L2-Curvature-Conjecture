import Curvature.Optical.ParallelFrame.RaySup.Four
import Curvature.Geometry.Gram
import Curvature.Geometry.Contraction
import Curvature.Geometry.RicciFrames
import Curvature.Sharp.Frame.Components

/-!
# Measuring the spatial derivative on the section

In `st:fm096-1:ray-sup` the base of integration remains Cartesian.
The covariant derivative instead uses one inverse metric on the
spatial slot. Its norm is the sum of squares in any orthonormal
frame, with no bound on the inverse metric needed.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.RaySup

open Sharp (X)
open Sharp.Frame (Basis₂ basis)

abbrev Base := ℝ × X

structure Metric (s : ℝ) where
  γ : Base → Chart.Form X
  continuous : ContinuousOn γ (strip s)
  symm : ∀ z ∈ strip s, ∀ v w, γ z v w = γ z w v
  positive : ∀ z ∈ strip s, ∀ v, v ≠ 0 → 0 < γ z v v

def spatialNorm {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (G : Chart.Form X) (D : X →L[ℝ] W) :=
  √(∑ i, ∑ j, (Chart.gram G basis)⁻¹ i j * ⟪D (basis i),D (basis j)⟫)

variable {s : ℝ} {e : Basis₂} {G : Chart.Form X}

theorem spatialNorm_eq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ho : Observer.OrthoFrame G.toBilinForm e) (D : X →L[ℝ] W) :
    spatialNorm G D = √(∑ i, ‖D (e i)‖^2) := by
  rw [spatialNorm,Chart.gram,ho.inverse_gram basis]
  apply congrArg Real.sqrt
  simp only [Matrix.of_apply,Finset.sum_mul]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← real_inner_self_eq_norm_sq,← basis.sum_repr (e i)]
  simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [real_inner_comm]

theorem spatialNorm_bound {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ho : Observer.OrthoFrame G.toBilinForm e) (D : X →L[ℝ] W) (v : X) :
    ‖D v‖ ≤ √(G v v) * spatialNorm G D := by
  have he : G v v = ∑ i, (e.repr v i)^2 := ho.squared v
  rw [he,spatialNorm_eq ho]
  conv_lhs => rw [← e.sum_repr v,map_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [map_smul,norm_smul,Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |e.repr v i|) (fun i => ‖D (e i)‖)

variable {V : Base → Type*} [∀ z, NormedAddCommGroup (V z)]
    [∀ z, InnerProductSpace ℝ (V z)]

abbrev Derivative (V : Base → Type*) [∀ z, NormedAddCommGroup (V z)]
    [∀ z, InnerProductSpace ℝ (V z)] := ∀ z, Base →L[ℝ] V z

def spacePart (D : Derivative V) (z : Base) :=
  (D z).comp (ContinuousLinearMap.inr ℝ ℝ X)

def temporal (D : Derivative V) (z : Base) := ‖D z (1,0)‖

def spatial (m : Metric s) (D : Derivative V) (z : Base) :=
  spatialNorm (m.γ z) (spacePart D z)

namespace Metric
variable (m : Metric s) {z : Base}

theorem frame (hz : z ∈ strip s) :
    ∃ b : Basis₂, Observer.OrthoFrame (m.γ z).toBilinForm b :=
  exists_ortho_frame (B := (m.γ z).toBilinForm) (m.symm z hz) (m.positive z hz)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))

theorem spatial_le {A : ℝ} (hz : z ∈ strip s) (D : Derivative V)
    (h : ∀ v, m.γ z v v ≤ A * ‖v‖^2) (v : X) :
    ‖D z (0,v)‖ ≤ √A * ‖v‖ * spatial m D z := by
  obtain ⟨b,hb⟩ := m.frame hz
  have hu := spatialNorm_bound hb (spacePart D z) v
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact (Real.sqrt_le_sqrt (h v)).trans_eq (by
    rw [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)])

theorem spatial_continuous (D : Derivative V)
    (h : ∀ v w : Base, ContinuousOn (fun z => ⟪D z v,D z w⟫) (strip s)) :
    ContinuousOn (spatial m D) (strip s) := by
  let G (z : strip s) := Chart.gram (m.γ z.val) basis
  have hc : Continuous G := by
    refine continuous_matrix fun i j => ?_
    simp only [G,Chart.gram_apply]
    exact (m.continuous.restrict.clm_apply continuous_const).clm_apply continuous_const
  have hi : Continuous (fun z => (G z)⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun z =>
      (continuousAt_matrix_inv (G z) ?_).comp hc.continuousAt
    have hp : (G z).det ≠ 0 :=
      (gram_det_positive basis (m.γ z.val).toBilinForm
        (m.symm z.val z.property) (m.positive z.val z.property)).ne'
    simpa only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv] using
      continuousAt_inv₀ hp
  rw [continuousOn_iff_continuous_restrict]
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hi.matrix_elem i j).mul (h (0,basis i) (0,basis j)).restrict).sqrt

end Metric
end Curvature.Optical.RaySup
