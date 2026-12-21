import Curvature.Parabolic.GraphSetting
import Curvature.Initial.Annulus.Theorem
import Curvature.Initial.Annulus.InputBounds.Comparison

/-!
# Smooth normalized cutoff data

Definition 43.5 (`st:fm054-1:cutoff-input`). The metric inverse,
projected second form and all their Cartesian derivatives use a
single set of parameters. Pass from each open plateau to the closed
plateau by continuity of the full iterated derivative.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.CutoffInput

open Extension.Classical (X Sym eSym Choices Setup Matrix3 matrixField metricTrace project
  entries entries_e shellTransition Elliptic)
open Atoms.NormalizedWeights (scaleH scaleK)

variable {c : Choices} {S : Setup c} {p : Parameters S} (D : CutoffInput p)

theorem physical_smooth : ContDiff ℝ ∞ D.h ∧ ContDiff ℝ ∞ D.l := by
  rw [D.h_eq,D.l_eq]
  exact ⟨Extension.Classical.Interior.matrix_smooth D.physical.smooth.1,
    Extension.Classical.Interior.matrix_smooth D.physical.smooth.2⟩

theorem smooth_cut (p : Parameters S) : ContDiff ℝ ∞ (ξ p) :=
  p.cut.smooth.comp (f := fun y : X => (4:ℝ) • y) (by fun_prop)

theorem smooth_metric : ContDiff ℝ ∞ D.g :=
  contDiff_const.add ((smooth_cut p).smul (D.physical_smooth.1.sub contDiff_const))

theorem smooth_inverse : ContDiff ℝ ∞ (fun x => (D.g x)⁻¹) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse ℝ (D.positive x).isUnit.unit).comp x D.smooth_metric.contDiffAt

theorem smooth_second : ContDiff ℝ ∞ D.k :=
  contDiffOn_univ.mp (Extension.Classical.Interior.local_project_smooth D.smooth_metric
    ((smooth_cut p).smul D.physical_smooth.2) (fun x _ => D.positive x))

theorem symmetric (x : X) : (D.k x).IsSymm := by
  have he : (D.l x).IsSymm := by
    rw [D.l_eq]
    exact (Extension.Classical.mem_Sym _).mp ((scaleK 1 D.w.k) x).property
  have hg := Matrix.isHermitian_iff_isSymm.mp (D.positive x).isHermitian
  exact (he.smul _).sub (hg.smul _)

theorem trace (x : X) : metricTrace D.g D.k x = 0 :=
  Extension.Classical.Residual.project_trace (D.positive x)
    (Matrix.isHermitian_iff_isSymm.mp (D.positive x).isHermitian) _

theorem graph_data : Parabolic.Graph.Data 1 D.g D.k :=
  ⟨one_pos,D.smooth_metric,D.smooth_second,D.positive,D.symmetric,fun _ hx => D.outer hx.le⟩

private theorem jets {f g : X → Matrix3} {U : Set X} (hu : IsOpen U)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (he : EqOn f g U) (m : ℕ) :
    EqOn (iteratedFDeriv ℝ m f) (iteratedFDeriv ℝ m g) (closure U) := by
  have hm := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hc : EqOn (iteratedFDeriv ℝ m f) (iteratedFDeriv ℝ m g) U :=
    fun _ hx => ((he.eventuallyEq_of_mem (hu.mem_nhds hx)).iteratedFDeriv ℝ m).eq_of_nhds
  exact hc.closure (hf.continuous_iteratedFDeriv hm) (hg.continuous_iteratedFDeriv hm)

theorem inner_jets (m : ℕ) {x : X} (hx : ‖x‖ ≤ 3/4) :
    iteratedFDeriv ℝ m D.g x = iteratedFDeriv ℝ m D.h x ∧
    iteratedFDeriv ℝ m D.k x = iteratedFDeriv ℝ m D.l x := by
  have hm : x ∈ closure (ball (0:X) (3/4)) := by
    rw [closure_ball _ (by norm_num : (3:ℝ)/4 ≠ 0),mem_closedBall_zero_iff]
    exact hx
  exact ⟨jets isOpen_ball D.smooth_metric D.physical_smooth.1
    (fun _ hy => (D.inner (mem_ball_zero_iff.mp hy).le).1) m hm,
    jets isOpen_ball D.smooth_second D.physical_smooth.2
    (fun _ hy => (D.inner (mem_ball_zero_iff.mp hy).le).2) m hm⟩

theorem outer_jets (m : ℕ) {x : X} (hx : 1 ≤ ‖x‖) :
    iteratedFDeriv ℝ m D.g x = iteratedFDeriv ℝ m (fun _ : X => (1:Matrix3)) x ∧
    iteratedFDeriv ℝ m D.k x = iteratedFDeriv ℝ m (fun _ : X => (0:Matrix3)) x := by
  have hm : x ∈ closure (closedBall (0:X) 1)ᶜ := by
    rw [closure_compl,interior_closedBall _ one_ne_zero]
    simpa [mem_ball] using hx
  have he (y : X) (hy : y ∈ (closedBall (0:X) 1)ᶜ) : D.g y = 1 ∧ D.k y = 0 :=
    D.outer (lt_of_not_ge (fun h => hy (mem_closedBall_zero_iff.mpr h))).le
  exact ⟨jets isClosed_closedBall.isOpen_compl D.smooth_metric contDiff_const
    (fun y hy => (he y hy).1) m hm,
    jets isClosed_closedBall.isOpen_compl D.smooth_second contDiff_const
    (fun y hy => (he y hy).2) m hm⟩

end Curvature.Initial.Annulus.CutoffInput
