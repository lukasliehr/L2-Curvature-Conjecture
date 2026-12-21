import Curvature.Geometry.Bochner.Derivative

/-!
# The scalar Bochner formula in coordinates

For `st:geometry:bochner-lemma`, compute the derivative of the raised
differential from metric compatibility. Differentiating the squared
length a second time gives the ordinary inverse-metric contraction of
the Hessian and the contraction with the traced third derivative.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {U : Set E} {x : E} {f : E → ℝ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]

def gradientSquare (g : E → Form E) (f : E → ℝ) (x : E) :=
  fderiv ℝ f x (scalarGradient g f x)

def formSquare (g : E → Form E) (x : E) (b : Basis ι ℝ E) (T : Form E) :=
  ∑ i, ∑ j, (gram (g x) b)⁻¹ i j * cometric g x (T (b i)) (T (b j))

namespace IsMetricOn

variable (hg : IsMetricOn g U)

include hg

theorem scalarGradient_pairing (f : E → ℝ) (hx : x ∈ U) :
    g x (scalarGradient g f x) = fderiv ℝ f x :=
  (hg.invertible x hx).self_apply_inverse _

theorem cometric_sum [FiniteDimensional ℝ E] (hx : x ∈ U) (b : Basis ι ℝ E) (α β : Lin E ℝ) :
    cometric g x α β = ∑ i, ∑ j, (gram (g x) b)⁻¹ i j * α (b i) * β (b j) := by
  let v := (g x).inverse β
  change α v = _
  conv_lhs => rw [← b.sum_repr v, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, hg.coord_inverse_gram hx, Finset.sum_mul]
  unfold v
  rw [(hg.invertible _ hx).self_apply_inverse]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [CompleteSpace E]

theorem smooth_gradientSquare (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (gradientSquare g f) U :=
  (hf.fderiv_of_isOpen hg.isOpen (by simp)).clm_apply (hg.smooth_scalarGradient hf)

theorem scalarGradient_deriv (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) (u : E) :
    fderiv ℝ (scalarGradient g f) x u + christoffel g x u (scalarGradient g f x) =
      (g x).inverse (scalarHessian g f x u) := by
  have hn := hg.isOpen.mem_nhds hx
  have hd := ((hg.smooth.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have ha := (((hf.fderiv_of_isOpen hg.isOpen (m := ∞) (by simp)).contDiffAt hn).differentiableAt
    (by simp)).hasFDerivAt
  have hv := (((hg.smooth_scalarGradient hf).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have he : g x (fderiv ℝ (scalarGradient g f) x u) +
      fderiv ℝ g x u (scalarGradient g f x) = fderiv ℝ (fderiv ℝ f) x u :=
    DFunLike.congr_fun (hasFDerivAt_unique_on (hg.isOpen.uniqueDiffOn _ hx) hx
      (hd.clm_apply hv) ha (fun _ hy => hg.scalarGradient_pairing f hy)) u
  apply (hg.invertible x hx).injective
  rw [(hg.invertible x hx).self_apply_inverse, map_add]
  ext w
  rw [add_apply, scalarHessian, oneFormD_apply, ← he, add_apply, hg.compatible hx,
    hg.scalarGradient_pairing f hx]
  abel

theorem gradientSquare_deriv (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) (u : E) :
    fderiv ℝ (gradientSquare g f) x u =
      2 * scalarHessian g f x u (scalarGradient g f x) := by
  have hn := hg.isOpen.mem_nhds hx
  have ha := (((hf.fderiv_of_isOpen hg.isOpen (m := ∞) (by simp)).contDiffAt hn).differentiableAt
    (by simp)).hasFDerivAt
  have hv := (((hg.smooth_scalarGradient hf).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have he : fderiv ℝ (gradientSquare g f) x u =
      fderiv ℝ f x (fderiv ℝ (scalarGradient g f) x u) +
        fderiv ℝ (fderiv ℝ f) x u (scalarGradient g f x) := DFunLike.congr_fun (ha.clm_apply hv).fderiv u
  have h := congrArg (fderiv ℝ f x) (hg.scalarGradient_deriv hf hx u)
  rw [map_add, ← cometric, hg.cometric_symm hx] at h
  change _ = scalarHessian g f x u (scalarGradient g f x) at h
  rw [he, scalarHessian, oneFormD_apply]
  rw [scalarHessian, oneFormD_apply] at h
  linarith

theorem gradientSquare_hessian (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) (u v : E) :
    scalarHessian g (gradientSquare g f) x u v =
      2 * (cometric g x (scalarHessian g f x u) (scalarHessian g f x v) +
        formD g (scalarHessian g f) x u v (scalarGradient g f x)) := by
  let T := scalarHessian g f
  let Y := scalarGradient g f
  have hn := hg.isOpen.mem_nhds hx
  have ht : DifferentiableAt ℝ T x :=
    ((hg.smooth_scalarHessian hf).contDiffAt hn).differentiableAt (by simp)
  have hy : DifferentiableAt ℝ Y x :=
    ((hg.smooth_scalarGradient hf).contDiffAt hn).differentiableAt (by simp)
  have hq := ((((hg.smooth_gradientSquare hf).fderiv_of_isOpen hg.isOpen (m := ∞)
    (by simp)).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hv := (hasFDerivAt_eval ht.hasFDerivAt v).clm_apply hy.hasFDerivAt
  have he : fderiv ℝ (fderiv ℝ (gradientSquare g f)) x u v =
      2 * (T x v (fderiv ℝ Y x u) + fderiv ℝ T x u v (Y x)) :=
    DFunLike.congr_fun (hasFDerivAt_unique_on (hg.isOpen.uniqueDiffOn _ hx) hx
      (hasFDerivAt_eval hq v) (hv.const_smul (2:ℝ)) (fun _ hz => hg.gradientSquare_deriv hf hz v)) u
  have hY : (g x).inverse (T x u) = fderiv ℝ Y x u + christoffel g x u (Y x) :=
    (hg.scalarGradient_deriv hf hx u).symm
  change oneFormD g (fderiv ℝ (gradientSquare g f)) x u v =
    2 * (cometric g x (T x u) (T x v) + formD g T x u v (Y x))
  rw [oneFormD_apply, he, hg.gradientSquare_deriv hf hx, formD_apply ht, hg.cometric_symm hx,
    cometric, hY, map_add]
  change _ - 2 * T x _ (Y x) = _
  ring

omit [CompleteSpace E] in
theorem bochner_scalar [FiniteDimensional ℝ E] (hf : ContDiffOn ℝ ∞ f U)
    (hx : x ∈ U) (b : Basis ι ℝ E) :
    (1/2:ℝ) * scalarLaplace g (gradientSquare g f) x =
      formSquare g x b (scalarHessian g f x) +
        fderiv ℝ (scalarLaplace g f) x (scalarGradient g f x) +
        ricci g x (scalarGradient g f x) (scalarGradient g f x) := by
  letI := FiniteDimensional.complete ℝ E
  rw [add_assoc, ← hg.bochner_one_form hf hx b, scalarLaplace, hg.metricTrace_eq_sum hx b,
    formSquare]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hg.gradientSquare_hessian hf hx]
  ring

end IsMetricOn
end Curvature.Chart
