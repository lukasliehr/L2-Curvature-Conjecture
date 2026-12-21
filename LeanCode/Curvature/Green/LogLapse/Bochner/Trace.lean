import Curvature.Green.LogLapse.Basic
import Curvature.Green.Laplacian.Hessian
import Curvature.DivCurl.Notation.Geometry

/-!
# Scalar differential and trace in a spatial frame

For `st:global-maximal:lapse-W2`, take the trace of the covariant
derivative of a one-form. With a scalar multiple of a differential
this gives the Laplacian chain rule without choosing coordinates.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Green.LogLapse

open Harmonic (X laplacian)
open DivCurl (Frame tensorBlock)
open Bochner (dfTensor)
open Tensor

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₀" => Initial.basis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {x : M}
    {a b w : M → ℝ} {A B : Field X M 0 1}

/-- Coordinates of a raised differential in an orthonormal basis. -/
theorem gradient_coord (e : Frame hg x) (w : M → ℝ) (i : Spatial) :
    e.val.repr (gradient I g w x) i = mvfderiv I w x (e.val i) :=
  (e.property.coord _ _).symm.trans (hg.gradient_pairing _ _ _)

theorem gradient_sum (e : Frame hg x) (a b : M → ℝ) :
    (∑ i, mvfderiv I a x (e.val i) * mvfderiv I b x (e.val i)) =
      mvfderiv I a x (gradient I g b x) := by
  conv_rhs => rw [← e.val.sum_repr (gradient I g b x)]
  simp only [map_sum,map_smul,smul_eq_mul,gradient_coord hg]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem f_eq (w : M → ℝ) (x : M) : f hg w x = z hg w x ^ 2 := by
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  rw [z,DivCurl.differentialNorm_sq hg w e]
  change (g x).toBilinForm _ _ = _
  rw [e.property.squared]
  simp only [gradient_coord hg]
  rfl

theorem frame_hessian (hw : ContMDiff I ℝ₀ ∞ w) (e : Frame hg x) :
    laplacian hg w x =
      ∑ i, tensorBlock e.val (hessian b₀ hg.toSmoothMetric w x) i i := by
  have hh := Green.hessian_tensor hg.toSmoothMetric b₀ isOpen_univ
    (hw.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiffOn
    (mem_univ x)
  letI := tangent_finite I x
  rw [hh,Harmonic.laplacian,SmoothMetric.divergence,LinearMap.trace_eq_matrix_trace ℝ e.val]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.property.coord,tensorBlock,Matrix.of_apply,components_eq_evaluate,ofFormField,
    ofBilinear_apply]
  rfl

def traceAt (e : Frame hg x) (A : Field X M 0 1) : ℝ :=
  ∑ i, components e.val 0 1 (covAt b₀ hg.toSmoothMetric A x (e.val i)) (Fin.elim0,![i])

theorem regular_df (hw : ContMDiff I ℝ₀ ∞ w) :
    RegularOn b₀ ∞ (dfTensor b₀ hg.toSmoothMetric w) univ :=
  smooth_covariantDerivative hg.toSmoothMetric isOpen_univ
    (smooth_scalar b₀ isOpen_univ hw.contMDiffOn)

theorem regular_smul_df (ha : ContMDiff I ℝ₀ ∞ a) (hw : ContMDiff I ℝ₀ ∞ w) :
    RegularOn b₀ ∞ (a • dfTensor b₀ hg.toSmoothMetric w) univ := by
  intro χ hχ i j
  have hs := smooth_scalar b₀ isOpen_univ ha.contMDiffOn
  refine ((hs χ hχ Fin.elim0 Fin.elim0).mul (regular_df hg hw χ hχ i j)).congr ?_
  intro y hy
  rw [inChart_scalar b₀ hχ _ _ _ hy.1]
  simp only [inChart,Pi.smul_apply',map_smul,smul_eq_mul]

theorem traceAt_df (hw : ContMDiff I ℝ₀ ∞ w) (e : Frame hg x) :
    traceAt hg e (dfTensor b₀ hg.toSmoothMetric w) = laplacian hg w x := by
  rw [traceAt,frame_hessian hg hw e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← covariantDerivative_insert,insert_basis,tensorBlock,Matrix.of_apply]
  have hi : Fin.cons i (α := fun _ => Spatial) ![i] = ![i,i] := by
    funext j
    fin_cases j <;> rfl
  rw [hi]
  rfl

theorem traceAt_add (hA : RegularOn b₀ ∞ A univ) (hB : RegularOn b₀ ∞ B univ)
    (e : Frame hg x) :
    traceAt hg e (A+B) = traceAt hg e A + traceAt hg e B := by
  rw [traceAt,traceAt,traceAt,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let Y : TangentField X M := fun _ => e.val i
  have h := covAlong_add hg.toSmoothMetric Y isOpen_univ (mem_univ x) hA hB
  simp only [covAlong,Y] at h
  rw [h,map_add,Pi.add_apply]

theorem traceAt_smul_df (ha : ContMDiff I ℝ₀ ∞ a) (hw : ContMDiff I ℝ₀ ∞ w)
    (e : Frame hg x) :
    traceAt hg e (a • dfTensor b₀ hg.toSmoothMetric w) =
      mvfderiv I a x (gradient I g w x) + a x * laplacian hg w x := by
  rw [← traceAt_df hg hw e,← gradient_sum hg e,traceAt,traceAt,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let Y : TangentField X M := fun _ => e.val i
  have h := covAlong_leibniz hg.toSmoothMetric Y isOpen_univ (mem_univ x)
    (regular_df hg hw) ha.contMDiffOn
  simp only [covAlong,Y,Curvature.act] at h
  rw [h,map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,oneForm_component,Bochner.df_apply _ hw]
  rfl

end Curvature.Green.LogLapse
