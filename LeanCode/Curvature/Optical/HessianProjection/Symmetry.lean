import Curvature.Connection.Setting.Operators
import Curvature.Optical.AngularGeometry.SubmanifoldConnection

/-!
# The covariant Hessian of a scalar of class C²

Lemma `st:fm143-1:hessian-projection`, first part. The metric is smooth and nondegenerate on a
manifold with corners and the scalar is C² at the point. Then its gradient is differentiable, the
Hessian is given by `D²f(X,Y) = X(Yf)-(D_XY)f`, and in the preferred chart it is
`X^iY^j(∂_i∂_jf-Γ^k_{ij}∂_kf)`. Symmetry follows from the symmetry of the second derivative and of
the Christoffel symbols. At a boundary point, in particular at a time face, all derivatives are
taken in the chart image, which is contained in the closure of its interior.
-/

open Filter Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.HessianProjection

open AngularGeometry Chart
open Connection (hessian)

variable {E H M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {f : M → ℝ} {p q : M}

variable (I f p) in
/-- The scalar in the preferred chart at p. -/
def chartScalar (y : E) : ℝ := f ((extChartAt I p).symm y)

variable (I f p) in
/-- The differential of the scalar in the preferred chart at p. -/
def chartDifferential : E → E →L[ℝ] ℝ :=
  fderivWithin ℝ (chartScalar I f p) (extChartAt I p).target

/-- The chain rule for a function of the chart coordinates, also at boundary points. -/
theorem hasMFDerivAt_chart {φ : E → X} (hq : q ∈ (extChartAt I p).source)
    (hφ : DifferentiableWithinAt ℝ φ (extChartAt I p).target (extChartAt I p q)) :
    HasMFDerivAt I 𝓘(ℝ,X) (φ ∘ extChartAt I p) q
      ((fderivWithin ℝ φ (extChartAt I p).target (extChartAt I p q)).comp (chartD I p q)) := by
  have hc : HasMFDerivAt I 𝓘(ℝ,E) (extChartAt I p) q (chartD I p q) :=
    (mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hq)).hasMFDerivAt
  exact (hφ.hasFDerivWithinAt.hasMFDerivWithinAt.comp q hc.hasMFDerivWithinAt
    (extChartAt I p).mapsTo).hasMFDerivAt (extChartAt_source_mem_nhds' hq)

section Scalar
variable (hf : ContMDiffAt I 𝓘(ℝ,ℝ) 2 f p)
include hf

omit [IsManifold I ∞ M] in
theorem chartScalar_c2 : ContDiffWithinAt ℝ 2 (chartScalar I f p) (extChartAt I p).target
    (extChartAt I p p) :=
  ((contMDiffAt_iff.mp hf).2).mono (extChartAt_target_subset_range p)

omit [IsManifold I ∞ M] in
theorem chartDifferential_c1 : ContDiffWithinAt ℝ 1 (chartDifferential I f p)
    (extChartAt I p).target (extChartAt I p p) :=
  (chartScalar_c2 hf).fderivWithin_right (uniqueDiffOn_extChartAt_target p) (by norm_num)
    (mem_extChartAt_target p)

/-- Near p the differential of the scalar is given by its chart differential. -/
theorem differential_near : ∀ᶠ q in 𝓝 p, ∀ v : TangentSpace I q,
    mvfderiv I f q v = chartDifferential I f p (extChartAt I p q) (chartD I p q v) := by
  have h₁ : ∀ᶠ y in 𝓝[(extChartAt I p).target] (extChartAt I p p),
      ContDiffWithinAt ℝ 2 (chartScalar I f p) (extChartAt I p).target y := by
    have h := (chartScalar_c2 hf).eventually (by simp)
    rwa [insert_eq_of_mem (mem_extChartAt_target p)] at h
  have h₂ : Tendsto (extChartAt I p) (𝓝 p) (𝓝[(extChartAt I p).target] (extChartAt I p p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_extChartAt p,
      mem_of_superset (extChartAt_source_mem_nhds p) (extChartAt I p).mapsTo⟩
  filter_upwards [h₂.eventually h₁,extChartAt_source_mem_nhds (I := I) p] with q hq hs v
  have h := hasMFDerivAt_chart hs (hq.differentiableWithinAt (by norm_num))
  have he : f =ᶠ[𝓝 q] chartScalar I f p ∘ extChartAt I p := by
    filter_upwards [extChartAt_source_mem_nhds' hs] with r hr
    exact (congrArg f ((extChartAt I p).left_inv hr)).symm
  exact DFunLike.congr_fun (h.congr_of_eventuallyEq he).mfderiv v

end Scalar

variable [FiniteDimensional ℝ E] (hg : SmoothMetric I g)

/-- The Levi-Civita connection is metric on fields that are differentiable at the point. -/
theorem metric_derivative {Y Z : ∀ q : M, TangentSpace I q}
    (hY : MDifferentiableAt I I.tangent (T% Y) p) (hZ : MDifferentiableAt I I.tangent (T% Z) p)
    (u : TangentSpace I p) : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun q => g q (Y q) (Z q)) p ∧
      mvfderiv I (fun q => g q (Y q) (Z q)) p u =
        g p (hg.vectorDerivative Y p u) (Z p) + g p (Y p) (hg.vectorDerivative Z p u) := by
  have hi : MDifferentiableAt I I (id : M → M) p := mdifferentiableAt_id
  have h (W : ∀ q : M, TangentSpace I q) (hW : MDifferentiableAt I I.tangent (T% W) p) :
      Along.Smooth I I (id : M → M) p W ∧
        Along.derivative I (j := (id : M → M)) hg W p u = hg.vectorDerivative W p u := by
    have h₁ := Along.derivative_ambient hg hi (Z := W) hW u
    rw [mfderiv_id] at h₁
    exact h₁
  exact (Along.rule (j := (id : M → M)) hg hi u).metric (h Y hY) (h Z hZ)

section Gradient
variable (hf : ContMDiffAt I 𝓘(ℝ,ℝ) 2 f p)
include hf

include hg in
/-- The chart components of the gradient are `g^{ij}∂_jf`, so it is differentiable at p. -/
theorem gradient_differentiable :
    MDifferentiableAt I I.tangent (T% fun q => gradient I g f q) p := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨U,A⟩ := hg.representative_spec p
  set G := hg.representative p
  have hx := mem_extChartAt_source (I := I) p
  refine (Along.smooth_iff (I := I) (J := I) (j := (id : M → M)) mdifferentiableAt_id _).mpr ?_
  have h₁ := hasMFDerivAt_chart (I := I) (φ := fun y => (G y).inverse) hx
    (((A.metric.smooth_inverse.contDiffAt (A.metric.isOpen.mem_nhds A.mem)).differentiableAt
      (by simp)).differentiableWithinAt)
  have h₂ := hasMFDerivAt_chart (I := I) hx
    ((chartDifferential_c1 hf).differentiableWithinAt (by norm_num))
  have h₃ := (mvfderiv_apply₂ h₁.mdifferentiableAt h₂.mdifferentiableAt).1
  refine h₃.congr_of_eventuallyEq ?_
  filter_upwards [differential_near hf,extChartAt_source_mem_nhds (I := I) p,
    (continuousAt_extChartAt p).preimage_mem_nhds (A.metric.isOpen.mem_nhds A.mem)] with q hq hs hU
  have hi := A.metric.invertible _ hU
  change chartD I p q (gradient I g f q) = (G (extChartAt I p q)).inverse _
  apply hi.injective
  refine Eq.trans ?_ (hi.self_apply_inverse _).symm
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v,rfl⟩ := (chartD_invertible I hs).surjective v
  rw [A.eval hs hU,hg.gradient_pairing]
  exact hq v

/-- `D²f(X,Y) = X(Yf)-(D_XY)f` for every field Y that is differentiable at p. -/
theorem hessian_apply {Y : ∀ q : M, TangentSpace I q}
    (hY : MDifferentiableAt I I.tangent (T% Y) p) (u : TangentSpace I p) :
    MDifferentiableAt I 𝓘(ℝ,ℝ) (fun q => mvfderiv I f q (Y q)) p ∧
      hessian hg f p u (Y p) = mvfderiv I (fun q => mvfderiv I f q (Y q)) p u -
        mvfderiv I f p (hg.vectorDerivative Y p u) := by
  have h := metric_derivative hg (gradient_differentiable hg hf) hY u
  have he : (fun q => g q (gradient I g f q) (Y q)) = fun q => mvfderiv I f q (Y q) :=
    funext fun q => hg.gradient_pairing f q (Y q)
  rw [he,hg.gradient_pairing] at h
  exact ⟨h.1,by rw [h.2,add_sub_cancel_right]; rfl⟩

/-- The coordinate formula `X^iY^j(∂_i∂_jf-Γ^k_{ij}∂_kf)` in the preferred chart. -/
theorem hessian_chart (u v : TangentSpace I p) : hessian hg f p u v =
    fderivWithin ℝ (chartDifferential I f p) (extChartAt I p).target (extChartAt I p p)
        (chartD I p p u) (chartD I p p v) -
      chartDifferential I f p (extChartAt I p p) (christoffel (hg.representative p)
        (extChartAt I p p) (chartD I p p u) (chartD I p p v)) := by
  have hx := mem_extChartAt_source (I := I) p
  let Y (q : M) : TangentSpace I q := (chartD I p q).inverse (chartD I p p v)
  have hv : Y p = v := (chartD_invertible I hx).inverse_apply_self v
  have hc : ∀ᶠ q in 𝓝 p, chartD I p q (Y q) = chartD I p p v := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) p] with q hq
    exact (chartD_invertible I hq).self_apply_inverse _
  have hY' : MDifferentiableAt I 𝓘(ℝ,E) (Along.entry I (id : M → M) p Y) p :=
    (mdifferentiableAt_const (c := chartD I p p v)).congr_of_eventuallyEq hc
  have hY : MDifferentiableAt I I.tangent (T% Y) p :=
    (Along.smooth_iff (I := I) (J := I) (j := (id : M → M)) mdifferentiableAt_id Y).mpr hY'
  have hd : chartD I p p (hg.vectorDerivative Y p u) = christoffel (hg.representative p)
      (extChartAt I p p) (chartD I p p u) (chartD I p p v) := by
    have h₀ : mvfderiv I (Along.entry I (id : M → M) p Y) p = 0 :=
      (EventuallyEq.mfderiv_eq hc).trans mfderiv_const
    have h₁ : fderivWithin ℝ (vectorEntry I p Y) (extChartAt I p).target (extChartAt I p p)
        (chartD I p p u) = 0 := (vector_entry_deriv hY' u).trans (DFunLike.congr_fun h₀ u)
    rw [Current.tangent_derivative_apply,h₁,zero_add,hv]
  have h₂ := hasMFDerivAt_chart (I := I) hx
    ((chartDifferential_c1 hf).differentiableWithinAt (by norm_num))
  have h₃ := mvfderiv_apply₂ h₂.mdifferentiableAt
    (mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ,E)) (c := chartD I p p v))
  have h₄ : (fun q => mvfderiv I f q (Y q)) =ᶠ[𝓝 p]
      fun q => (chartDifferential I f p ∘ extChartAt I p) q (chartD I p p v) := by
    filter_upwards [differential_near hf,hc] with q hq hr
    rw [hq,hr]
    rfl
  have h := (hessian_apply hg hf hY u).2
  rw [hv] at h
  rw [h,(differential_near hf).self_of_nhds,hd]
  refine congrArg (· - _) ?_
  have h₅ : mvfderiv I (fun q => mvfderiv I f q (Y q)) p = mvfderiv I
      (fun q => (chartDifferential I f p ∘ extChartAt I p) q (chartD I p p v)) p :=
    h₄.mfderiv_eq
  rw [h₅,h₃.2 u]
  have h₆ : mvfderiv I (fun _ : M => chartD I p p v) p u = 0 :=
    DFunLike.congr_fun (mfderiv_const (I := I) (I' := 𝓘(ℝ,E)) (c := chartD I p p v)) u
  rw [h₆,map_zero,zero_add]
  exact congrArg (fun L : E →L[ℝ] ℝ => L (chartD I p p v)) (DFunLike.congr_fun h₂.mfderiv u)

/-- **Lemma** `st:fm143-1:hessian-projection`, first part. The covariant Hessian of a scalar of
class C² is symmetric for a smooth nondegenerate metric, also at boundary points. -/
theorem hessian_symm (u v : TangentSpace I p) : hessian hg f p u v = hessian hg f p v u := by
  obtain ⟨U,A⟩ := hg.representative_spec p
  have ht := mem_extChartAt_target (I := I) p
  have hs := (chartScalar_c2 hf).isSymmSndFDerivWithinAt (by simp)
    (uniqueDiffOn_extChartAt_target p) (extChartAt_target_subset_closure_interior ht) ht
  rw [hessian_chart hg hf,hessian_chart hg hf,A.metric.christoffel_symm A.mem]
  exact congrArg (· - _) (hs _ _)

end Gradient

end Curvature.Optical.HessianProjection
