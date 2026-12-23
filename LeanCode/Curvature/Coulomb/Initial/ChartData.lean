import Curvature.Connection.Temporal.TwoTests
import Curvature.Coulomb.Data.ConnectionVariation
import Curvature.Coulomb.Initial.ChartGeometry
import Curvature.Elliptic.ScalarChart.InitialLapse
import Curvature.Green.Laplacian.Gradient

/-!
# The structure equations as leaf data

For the uses of `st:fd038-2:geometry`. The two constraints `tr_g k = 0` and `div_g k = 0` are
written with the tensor and the covariant derivative of the leaf, as in `Coulomb.Datum`. The lapse
equation is written with the Laplacian of the leaf and `|k|_g²`, as in the initial lapse data.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Initial

open Harmonic (X)
open Chart (Form christoffel)
open Connection.Temporal (shape entriesL entries_form VacuumChart)
open CoordinateDensity (matrix)
open Elliptic.ScalarChart (tensorSquare tensorSquare_eq)
open NormalFoliation (slice)
open Optical
open Optical.NormalData (Event)
open Sobolev (axis)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "ξ" => OpenPartialHomeomorph.refl X

section Leaf

variable {J : Time.Domain} (P : SlabMetric J) (r : J) (x : X)

/-- The two definitions of the second form agree on the closed slab. -/
theorem leaf_second (u v : X) : Leaf.second P r x u v = shape P (r.val,x) u v := by
  have h := (time_unique J _ r.property).eq_deriv _ (Leaf.metric_entry P r x u v)
    (metric_evolution (w := (r.val,x)) (Leaf.slab_mem P r x) u v)
  have hn := P.n_pos (Leaf.slab_mem P r x)
  exact mul_left_cancel₀ (show -(2 * P.n (r.val,x)) ≠ 0 by linarith) (h.trans (by ring))

theorem leaf_matrix : matrix (Leaf.metric P r) x = leafGram P r.val x :=
  LocalBlock.gram_entries _

theorem leafGram_symm {t : ℝ} (ht : t ∈ J.carrier) : (leafGram P t x).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => P.h_symm (p := (t,x)) ⟨ht,mem_univ _⟩ _ _

/-- The covariant derivative of the leaf on the second form. -/
theorem leaf_cov (u v y : X) : cov (Leaf.riemannian P r).toSmoothMetric (Leaf.k P r) x ![u,v,y] =
    secondDerivative P (r.val,x) u v y := by
  refine (cov_cartesian (Leaf.riemannian P r) (Leaf.k_smooth P r) x u ![v,y]).trans ?_
  rw [Fin.sum_univ_two,← sub_sub]
  change fderiv ℝ (fun z => Leaf.second P r z v y) x u -
    Leaf.second P r x (christoffel (slice P.h r.val) x u v) y -
    Leaf.second P r x v (christoffel (slice P.h r.val) x u y) = _
  have hd := (leaf_shape_smooth (w := (r.val,x)) (Leaf.slab_mem P r x)).differentiable
    (by simp) x
  have h := DFunLike.congr_fun
    (Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hd.hasFDerivAt v) y).fderiv u
  rw [show (fun z => Leaf.second P r z v y) = fun z => slice (shape P) r.val z v y from
    funext fun z => leaf_second P r z v y,leaf_second,leaf_second,h]
  rfl

end Leaf

section Vacuum

variable (V : VacuumChart) (r : V.J) (x : X)

/-- The maximal condition in the form of the leaf data. -/
theorem leaf_trace : ∑ i, ∑ j, (matrix (Leaf.metric V.space r) x)⁻¹ i j *
    Leaf.k V.space r x ![axis i,axis j] = 0 := by
  rw [leaf_matrix]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    (V.maximal (r.val,x) (Leaf.slab_mem V.space r x))
  exact congrArg _ (leaf_second V.space r x _ _)

/-- The momentum constraint in the form of the leaf data. -/
theorem leaf_divergence (j : Fin 3) : ∑ i, ∑ l, (matrix (Leaf.metric V.space r) x)⁻¹ i l *
    cov (Leaf.riemannian V.space r).toSmoothMetric (Leaf.k V.space r) x
      ![axis l,axis i,axis j] = 0 := by
  rw [Finset.sum_comm,leaf_matrix]
  refine Eq.trans (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_)
    ((chart_equations V r.property x).divergence (axis j))
  rw [leaf_cov,(leafGram_symm V.space x r.property).inv.apply l i]

variable {V} {r}

theorem gram_ambient : Initial.Local.ambient (V.gram r) = Leaf.metric V.space r := by
  funext y
  change RicciCoordinates.form (entriesL (V.space.h (r.val,y))) = V.space.h (r.val,y)
  ext u v
  rw [RicciCoordinates.form_apply,entries_form]
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable (hg : Elliptic.ScalarChart.Metric (V.gram r))

theorem tensorSquare_second :
    tensorSquare hg (leafSecond V.space r.val) x = secondSquare V.space (r.val,x) := by
  rw [tensorSquare_eq,Initial.ForcedStrip.Norms.length_sq (hg.positive x)]
  simp only [dotProduct,Matrix.mulVec,Initial.ForcedStrip.Norms.matrix_apply,
    Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0,DivCurl.sum_tuples_succ,
    Finset.univ_eq_empty,Finset.prod_empty,one_mul,Fin.prod_univ_two]
  rfl

/-- The lapse equation `Δ_g n = n|k|_g²` with the Laplacian of the leaf. -/
theorem lapse_laplacian : Harmonic.laplacian hg.riemannian (fun y : X => V.space.n (r.val,y)) x =
    V.space.n (r.val,x) * tensorSquare hg (leafSecond V.space r.val) x := by
  have hf : ContDiff ℝ ∞ fun y : X => V.space.n (r.val,y) :=
    Connection.Temporal.leaf_smooth (Connection.Temporal.slab_chart.mp V.space.smooth_n)
      fun y => V.mem r.property y
  have h := Green.laplace_chart₂ (U := univ) hg.riemannian refl_chart (mem_univ x) isOpen_univ
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiff.contMDiffOn (mem_univ x)
  rw [tensorSquare_second,← (chart_equations V r.property x).lapse]
  refine h.trans ?_
  rw [gram_ambient,coefficients_refl]
  rfl

end Vacuum

end Curvature.Coulomb.Initial
