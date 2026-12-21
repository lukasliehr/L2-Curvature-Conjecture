import Curvature.Geometry.DifferentialBianchi.Lower

/-!
# Differentiating contractions

For `sc:geometry:bianchi` and `st:geometry:bochner-lemma`, the trace of
an endomorphism can be differentiated using its covariant derivative.
The extra commutator has zero trace. Raising an index commutes with
this rule by metric compatibility.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {U : Set E} {x : E}

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]

def metricTrace (g T : E → Form E) (x : E) : ℝ :=
  traceL (E := E) ((g x).inverse.comp (T x))

namespace IsMetricOn
variable (hg : IsMetricOn g U) (hx : x ∈ U)
include hg hx

theorem metricTrace_eq_sum (b : Basis ι ℝ E) (T : E → Form E) :
    metricTrace g T x = ∑ i, ∑ j, (gram (g x) b)⁻¹ i j * T x (b i) (b j) := by
  rw [metricTrace, traceL_eq_sum _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hg.coord_inverse_gram hx b,ContinuousLinearMap.comp_apply,
    (hg.invertible x hx).self_apply_inverse]

private theorem trace_deriv (b : Basis ι ℝ E) {S : E → Lin E E}
    (hd : DifferentiableAt ℝ S x) (u : E) :
    let Γ := christoffel g x u
    fderiv ℝ (fun y => traceL (S y)) x u =
      ∑ i, ∑ j, (gram (g x) b)⁻¹ i j *
        g x (fderiv ℝ S x u (b i) + Γ (S x (b i)) - S x (Γ (b i))) (b j) := by
  intro Γ
  let L := fderiv ℝ S x u + Γ.comp (S x) - (S x).comp Γ
  have he : traceL (Γ.comp (S x)) = traceL ((S x).comp Γ) :=
    LinearMap.trace_mul_comm ℝ Γ.toLinearMap (S x).toLinearMap
  have h : fderiv ℝ (fun y => traceL (S y)) x u = traceL L := by
    have hh := DFunLike.congr_fun
      ((traceL (E := E)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv u
    refine hh.trans ?_
    change traceL (fderiv ℝ S x u) = _
    rw [show L = _ from rfl, map_sub, map_add, he, add_sub_cancel_right]
  rw [h,traceL_eq_sum L b]
  exact Finset.sum_congr rfl fun i _ => hg.coord_inverse_gram hx b (L (b i)) i

theorem metricTrace_deriv (b : Basis ι ℝ E) {T : E → Form E}
    (ht : DifferentiableAt ℝ T x) (u : E) :
    fderiv ℝ (metricTrace g T) x u =
      ∑ i, ∑ j, (gram (g x) b)⁻¹ i j * formD g T x u (b i) (b j) := by
  letI := FiniteDimensional.complete ℝ E
  let S := fun y => (g y).inverse.comp (T y)
  have hs : DifferentiableAt ℝ S x :=
    ((hg.smooth_inverse.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)).clm_comp ht
  have hd := ((hg.smooth.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have he (y) (hy : y ∈ U) (v w : E) : g y (S y v) w = T y v w :=
    DFunLike.congr_fun ((hg.invertible y hy).self_apply_inverse (T y v)) w
  have h (v w : E) :
      g x (fderiv ℝ S x u v + christoffel g x u (S x v) - S x (christoffel g x u v)) w =
        formD g T x u v w := by
    have hl := hasFDerivAt_eval (hd.clm_apply (hasFDerivAt_eval hs.hasFDerivAt v)) w
    have hr := hasFDerivAt_eval (hasFDerivAt_eval ht.hasFDerivAt v) w
    have h' : g x (fderiv ℝ S x u v) w + fderiv ℝ g x u (S x v) w = fderiv ℝ T x u v w :=
      DFunLike.congr_fun (hasFDerivAt_unique_on (hg.isOpen.uniqueDiffOn _ hx) hx hl hr
        (fun y hy => he y hy v w)) u
    rw [hg.compatible hx,he _ hx] at h'
    rw [formD_apply ht, map_sub, map_add,sub_apply,add_apply,he _ hx,← h']
    abel
  exact (hg.trace_deriv hx b hs u).trans (by simp only [h])

private theorem ricciEnd_deriv (v w u t : E) :
    fderiv ℝ (fun y => ricciEnd g y v w) x u t =
      fderiv ℝ (curvatureOp (christoffel g)) x u t v w := by
  letI := FiniteDimensional.complete ℝ E
  let S := fun y => ricciEnd g y v w
  have hr := ((contDiffOn_curvatureOp hg.isOpen hg.smooth_christoffel).contDiffAt
    (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ S x :=
    ((flipOp (E := E) (F := E)).differentiableAt.comp x
      (((flipOp (E := E) (F := Lin E E)).differentiableAt.comp x hr).clm_apply
        (differentiableAt_const v))).clm_apply (differentiableAt_const w)
  have hl := hasFDerivAt_eval hs.hasFDerivAt t
  have hh := hasFDerivAt_eval (hasFDerivAt_eval (hasFDerivAt_eval hr.hasFDerivAt t) v) w
  exact DFunLike.congr_fun (hasFDerivAt_unique_on (hg.isOpen.uniqueDiffOn _ hx) hx
    hl hh (fun _ _ => rfl)) u

theorem ricci_deriv_eq_sum (b : Basis ι ℝ E) (u v w : E) :
    formD g (ricci g) x u v w =
      ∑ i, ∑ j, (gram (g x) b)⁻¹ i j * curvatureD g x u (b i) v (b j) w := by
  letI := FiniteDimensional.complete ℝ E
  let S := fun y => ricciEnd g y v w
  have hr := ((contDiffOn_curvatureOp hg.isOpen hg.smooth_christoffel).contDiffAt
    (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ S x :=
    ((flipOp (E := E) (F := E)).differentiableAt.comp x
      (((flipOp (E := E) (F := Lin E E)).differentiableAt.comp x hr).clm_apply
        (differentiableAt_const v))).clm_apply (differentiableAt_const w)
  have hd := (hg.smooth_ricci.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have he : fderiv ℝ (ricci g) x u v w = fderiv ℝ (fun y => traceL (S y)) x u :=
    (DFunLike.congr_fun (hasFDerivAt_eval (hasFDerivAt_eval hd.hasFDerivAt v) w).fderiv u).symm
  rw [formD_apply hd, he, hg.trace_deriv hx b hs, hg.ricci_eq_sum hx b (christoffel g x u v) w,
    hg.ricci_eq_sum hx b v (christoffel g x u w)]
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add,← mul_sub]
  congr 1
  rw [hg.lower_curvatureD hx]
  simp only [S, hg.ricciEnd_deriv hx,ricciEnd_apply,curvatureValue,curvatureOpDerivative,
    add_apply,sub_apply,ContinuousLinearMap.comp_apply,map_add,map_sub]
  abel

end IsMetricOn
end Curvature.Chart
