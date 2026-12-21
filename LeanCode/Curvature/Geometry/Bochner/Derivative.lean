import Curvature.Geometry.DifferentialBianchi.Trace

/-!
# Scalar Hessians and the covector commutator

For `st:geometry:bochner-lemma`, the first slot of a covariant derivative
is the differentiating direction. The curvature action on the covector
enters with a minus sign. Skewness in the last pair of the lowered
curvature turns this into a positive Ricci term after contraction.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {U : Set E} {x : E} {α : E → Lin E ℝ} {f : E → ℝ}

/-- The two slots of the derivative of a one-form. -/
def oneFormD (g : E → Form E) (α : E → Lin E ℝ) (x : E) : Form E :=
  fderiv ℝ α x - (ContinuousLinearMap.compL ℝ E E ℝ (α x)).comp (christoffel g x)

theorem oneFormD_apply (g : E → Form E) (α : E → Lin E ℝ) (x u v : E) :
    oneFormD g α x u v = fderiv ℝ α x u v - α x (christoffel g x u v) := rfl

def scalarHessian (g : E → Form E) (f : E → ℝ) := oneFormD g (fderiv ℝ f)

def scalarGradient (g : E → Form E) (f : E → ℝ) (x : E) := (g x).inverse (fderiv ℝ f x)

def scalarLaplace [FiniteDimensional ℝ E] (g : E → Form E) (f : E → ℝ) :=
  metricTrace g (scalarHessian g f)

namespace IsMetricOn
variable [CompleteSpace E] (hg : IsMetricOn g U)

include hg

theorem smooth_oneFormD (hα : ContDiffOn ℝ ∞ α U) :
    ContDiffOn ℝ ∞ (oneFormD g α) U := by
  let L : Lin (Lin E ℝ) (Lin (Lin E E) (Lin E ℝ)) := ContinuousLinearMap.compL ℝ E E ℝ
  have hc : ContDiffOn ℝ ∞ (fun x => L (α x)) U := L.contDiff.comp_contDiffOn hα
  exact (hα.fderiv_of_isOpen hg.isOpen (by simp)).sub (hc.clm_comp hg.smooth_christoffel)

theorem smooth_scalarHessian (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (scalarHessian g f) U :=
  hg.smooth_oneFormD (hf.fderiv_of_isOpen hg.isOpen (by simp))

theorem smooth_scalarGradient (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (scalarGradient g f) U :=
  hg.smooth_inverse.clm_apply (hf.fderiv_of_isOpen hg.isOpen (by simp))

omit [CompleteSpace E] in
theorem scalarHessian_symm (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) (v w : E) :
    scalarHessian g f x v w = scalarHessian g f x w v := by
  have he := (hf.contDiffAt (hg.isOpen.mem_nhds hx)).isSymmSndFDerivAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) v w
  rw [scalarHessian, oneFormD_apply, oneFormD_apply, he, hg.christoffel_symm hx]

private theorem derivative_oneFormD (hα : ContDiffOn ℝ ∞ α U) (hx : x ∈ U) (u v w : E) :
    fderiv ℝ (oneFormD g α) x u v w =
      fderiv ℝ (fderiv ℝ α) x u v w -
        (α x (fderiv ℝ (christoffel g) x u v w) + fderiv ℝ α x u (christoffel g x v w)) := by
  have hn := hg.isOpen.mem_nhds hx
  have ha := ((hα.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hd := (((hα.fderiv_of_isOpen hg.isOpen (m := ∞) (by simp)).contDiffAt hn).differentiableAt
    (by simp)).hasFDerivAt
  have hΓ := ((hg.smooth_christoffel.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have ht := (((hg.smooth_oneFormD hα).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hl := hasFDerivAt_eval (hasFDerivAt_eval ht v) w
  have hr := (hasFDerivAt_eval (hasFDerivAt_eval hd v) w).sub
    (ha.clm_apply (hasFDerivAt_eval (hasFDerivAt_eval hΓ v) w))
  exact DFunLike.congr_fun (hasFDerivAt_unique_on (hg.isOpen.uniqueDiffOn _ hx) hx hl hr
    (fun _ _ => rfl)) u

theorem oneForm_commutator (hα : ContDiffOn ℝ ∞ α U) (hx : x ∈ U) (u v w : E) :
    formD g (oneFormD g α) x u v w - formD g (oneFormD g α) x v u w =
      -α x (curvatureOp (christoffel g) x u v w) := by
  have hn := hg.isOpen.mem_nhds hx
  have hT := ((hg.smooth_oneFormD hα).contDiffAt hn).differentiableAt (by simp)
  have he := (hα.contDiffAt hn).isSymmSndFDerivAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) u v
  rw [formD_apply hT, formD_apply hT, hg.derivative_oneFormD hα hx,
    hg.derivative_oneFormD hα hx, he, hg.christoffel_symm hx v u]
  simp only [oneFormD_apply, curvatureOp_apply, map_sub, map_add]
  abel

theorem scalarHessian_commute (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) (u v w : E) :
    formD g (scalarHessian g f) x u w v =
      formD g (scalarHessian g f) x v u w + curvatureValue g x u v w (scalarGradient g f x) := by
  have hT := ((hg.smooth_scalarHessian hf).contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt
    (by simp)
  rw [formD_symm hg.isOpen hx hT (fun _ hy => hg.scalarHessian_symm hf hy),
    hg.curvatureValue_swap_last hx u v w, curvatureValue,
    hg.symm _ hx _ (scalarGradient _ _ _), scalarGradient, (hg.invertible x hx).self_apply_inverse]
  exact sub_eq_iff_eq_add'.mp (hg.oneForm_commutator
    (hf.fderiv_of_isOpen hg.isOpen (by simp)) hx u v w)

omit [CompleteSpace E] in
/-- The trace here is over the two differentiation slots, in any basis. -/
theorem bochner_one_form [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) (b : Basis ι ℝ E) (v : E) :
    (∑ i, ∑ k, (gram (g x) b)⁻¹ i k * formD g (scalarHessian g f) x (b i) (b k) v) =
      fderiv ℝ (scalarLaplace g f) x v + ricci g x v (scalarGradient g f x) := by
  letI := FiniteDimensional.complete ℝ E
  have hT := ((hg.smooth_scalarHessian hf).contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt
    (by simp)
  rw [scalarLaplace, hg.metricTrace_deriv hx b hT, hg.ricci_eq_sum hx b]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hg.scalarHessian_commute hf hx, mul_add]

end IsMetricOn
end Curvature.Chart
