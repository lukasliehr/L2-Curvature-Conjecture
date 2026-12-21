import Curvature.Geometry.Temporal.Regularity.Lapse
import Curvature.Geometry.Temporal.Notation
import Curvature.Geometry.Bochner
import Curvature.Harmonic.ChartBounds.Coordinates

/-!
# The lapse Hessian in normal parameters

For `st:fd010-1:normal-consequences`, differentiate at fixed time in
the spatial chart. This identifies the connection coefficients and
Hessian of the evolution system with those of the induced leaf metric.
No time derivative of the lapse is needed.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)
open Sobolev (axis)
open Chart Atlas

private theorem fixed_partial (f : Model → ℝ) (z : Model) (i : Fin 3)
    (hd : DifferentiableAt ℝ (fun y => f (z.1,y)) z.2) :
    AlongMap.part (NormalEvolution.space i) f z =
      fderiv ℝ (fun y => f (z.1,y)) z.2 (axis i) := by
  rw [NormalEvolution.space,Parameter.part_space]
  exact hd.lineDeriv_eq_fderiv

private theorem fixed_second (f : Model → ℝ) (z : Model) (i j : Fin 3)
    {U : Set X} (ho : IsOpen U) (hz : z.2 ∈ U)
    (hf : ContDiffOn ℝ ∞ (fun y => f (z.1,y)) U) :
    AlongMap.part (NormalEvolution.space i) (AlongMap.part (NormalEvolution.space j) f) z =
      fderiv ℝ (fderiv ℝ (fun y => f (z.1,y))) z.2 (axis i) (axis j) := by
  have he : (fun y => AlongMap.part (NormalEvolution.space j) f (z.1,y)) =ᶠ[𝓝 z.2]
      (fun y => fderiv ℝ (fun x => f (z.1,x)) y (axis j)) := by
    filter_upwards [ho.mem_nhds hz] with y hy
    exact fixed_partial f (z.1,y) j ((hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
  have hd := (((hf.fderiv_of_isOpen ho (m := ∞) (by simp)).contDiffAt
    (ho.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hh := (Chart.hasFDerivAt_eval hd (axis j)).congr_of_eventuallyEq he
  rw [fixed_partial _ _ _ hh.differentiableAt,hh.fderiv]
  rfl

namespace Parametrization

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [IsManifold S ∞ N] (P : Parametrization I g J t F) (h : Space I g J t)
    {z : Model} {χ : OpenPartialHomeomorph N X}

include P h

theorem smooth_spatial_lapse (s : J) :
    ContMDiff S 𝓘(ℝ,ℝ) ∞ (fun x => lapse I g t (F (s.val,x))) := by
  intro x
  let ψ := chartAt X x
  have hψ : ψ ∈ maximalAtlas S ∞ N := chart_mem_maximalAtlas (I := 𝓘(ℝ,X)) (n := ∞) x
  have hx : x ∈ ψ.source := mem_chart_source X x
  have hd := (P.lapse_smooth h hψ s.val s.property).contDiffAt
    (ψ.open_target.mem_nhds (ψ.map_source hx))
  apply (hd.comp_contMDiffAt (contMDiffAt_of_mem_maximalAtlas hψ hx)).congr_of_eventuallyEq
  filter_upwards [ψ.open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply,inLabels,ψ.left_inv hy]

theorem connection_spatial (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ J.carrier ×ˢ χ.target)
    (k i j : Fin 3) :
    NormalEvolution.connection (P.G χ) z k i j =
      christoffel (coefficients χ (P.metric z.1)) z.2 (axis i) (axis j) k := by
  have hg := P.riemannian h ⟨z.1,hz.1⟩
  have hs := Harmonic.smooth_metricMatrix hg hχ
  have hm := Harmonic.metricMatrix_two hg hχ
  have he : (fun a => Matrix.of fun b c => AlongMap.part (NormalEvolution.space a)
      (fun y => P.G χ y b c) z) = RicciCoordinates.grad (Harmonic.metricMatrix χ (P.metric z.1)) z.2 := by
    funext a
    ext b c
    have hd := ((RicciCoordinates.coord_regular hs b c).contDiffAt
      (χ.open_target.mem_nhds hz.2)).differentiableAt (by simp)
    rw [Matrix.of_apply,fixed_partial _ _ _ hd]
    exact RicciCoordinates.part_coord (hm.diff hz.2) a b c
  rw [NormalEvolution.connection,he]
  have hr := RicciCoordinates.Γ_chart hm hs hz.2 k i j
  rw [Harmonic.field_metricMatrix] at hr
  exact hr

theorem hessian_coefficients (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ J.carrier ×ˢ χ.target)
    (i j : Fin 3) :
    NormalEvolution.hessian (P.G χ) (P.n χ) z i j =
      scalarHessian (coefficients χ (P.metric z.1)) (fun x => P.n χ (z.1,x))
        z.2 (axis i) (axis j) := by
  have hf := P.lapse_smooth h hχ z.1 hz.1
  have hd := (hf.contDiffAt (χ.open_target.mem_nhds hz.2)).differentiableAt (by simp)
  rw [NormalEvolution.hessian,Matrix.of_apply,
    fixed_second _ _ i j χ.open_target hz.2 hf,scalarHessian,oneFormD_apply]
  congr 1
  let v := christoffel (coefficients χ (P.metric z.1)) z.2 (axis i) (axis j)
  change _ = fderiv ℝ (fun x => P.n χ (z.1,x)) z.2 v
  conv_rhs => rw [← (RicciCoordinates.basis 3).sum_repr v,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [P.connection_spatial h hχ hz,fixed_partial _ _ k hd,map_smul,smul_eq_mul,
    RicciCoordinates.basis_repr,RicciCoordinates.basis_apply]
  rfl

theorem hessian_spatial (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ J.carrier ×ˢ χ.target)
    (i j : Fin 3) :
    NormalEvolution.hessian (P.G χ) (P.n χ) z i j =
      Tensor.inChart Initial.basis χ (Tensor.hessian Initial.basis
        (P.riemannian h ⟨z.1,hz.1⟩).toSmoothMetric (fun x => lapse I g t (F (z.1,x))))
        Fin.elim0 ![i,j] z.2 := by
  rw [P.hessian_coefficients h hχ hz,
    Bochner.hessian_inChart _ hχ (P.smooth_spatial_lapse h ⟨z.1,hz.1⟩) _ _ hz.2]
  simp only [Initial.basis,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  rfl

end Parametrization
end Curvature.Temporal
