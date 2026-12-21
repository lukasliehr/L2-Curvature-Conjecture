import Curvature.Registration.HitTangency.Surface

/-!
# Transport of the maximal equation to the direct graph

Step 2 of `st:P0-match:causal:local`. Differentiate orthogonality
in the ambient chart and transport the resulting tangent derivative.
The pulled back unit conormal is a nonzero multiple of the graph
conormal. This common factor cancels in the maximal equation.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology Manifold

noncomputable section

namespace Curvature.Registration.HitTangency.Surface

open Harmonic (X)
open Sobolev (axis)
open Graph (MetricField directE directH conormal)
open Chart (christoffel)

local notation "Y" => Einstein.X
local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X N] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold S ∞ N] [IsManifold R ∞ M]
    {g : BilinearField R M} {j : N → M}
    {T : ∀ p : N, TangentSpace R (j p)} {o : DivCurl.TimeOrientation R g}
    {h : Hypersurface.Spacelike (E := X) g j T o}
    {G : MetricField} {f : X → ℝ} {x : X} (C : Surface h G f x)

omit [IsManifold S ∞ N] in
theorem location_diff : DifferentiableAt ℝ C.location x :=
  (((C.pull.contDiffAt C.mem).differentiableAt (by simp)).comp x
    ((graph_smooth C.height).differentiableAt (by simp))).congr_of_eventuallyEq C.position

omit [IsManifold S ∞ N] in
theorem normal_diff : DifferentiableAt ℝ C.unitNormal x := by
  have he := ((h.normal_smooth C.a).contMDiffAt
    (h.smooth.continuous.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds' C.rep.source))).mdifferentiableAt (by simp)
  exact mdifferentiableAt_iff_differentiableAt.mp (he.comp x C.regular.self_of_nhds)

omit [IsManifold S ∞ N] in
theorem orthogonal (i : Fin 3) :
    C.A (C.location x) (C.unitNormal x) (pushed C.φ f i x) = 0 := by
  rw [← C.tangent,location,Function.comp_apply,Function.comp_apply,unitNormal,
    C.rep.eval C.rep.source C.rep.mem,h.normal]

omit [IsManifold S ∞ N] in
theorem orthogonal_near (i : Fin 3) :
    (fun y => C.A (C.location y) (C.unitNormal y) (pushed C.φ f i y)) =ᶠ[𝓝 x] fun _ => 0 := by
  have hc : ContinuousAt (j ∘ C.ψ) x :=
    h.smooth.continuous.continuousAt.comp C.regular.self_of_nhds.continuousAt
  have hv : ∀ᶠ y in 𝓝 x, C.location y ∈ C.V :=
    C.location_diff.continuousAt.eventually (C.rep.metric.isOpen.eventually_mem C.rep.mem)
  filter_upwards [eventually_eventually_nhds.mpr C.position,
    eventually_eventually_nhds.mpr C.regular,eventually_eventually_nhds.mpr C.heights,
    hc.eventually (extChartAt_source_mem_nhds' C.rep.source),hv,
    (graph_smooth C.height).continuousAt.eventually (C.pull.source.isOpen.eventually_mem C.mem)]
    with y he hψ hf ha hb hu
  let D : Surface h G f y := ⟨C.ψ,C.a,C.A,C.V,C.φ,C.U,hu,C.pull,
    ⟨ha,hb,C.rep.metric,C.rep.agrees⟩,hψ,hf,he⟩
  exact D.orthogonal i

def covector : Y →L[ℝ] ℝ :=
  (C.A (C.location x) (C.unitNormal x)).comp (fderiv ℝ C.φ (graph f x))

omit [IsManifold S ∞ N] in
theorem covector_eq (v : Y) :
    C.covector v = C.covector (axis 0) * conormal (fderiv ℝ f x) v :=
  Graph.annihilator C.covector C.orthogonal v

omit [IsManifold S ∞ N] in
theorem factor_ne : C.covector (axis 0) ≠ 0 := by
  intro hz
  obtain ⟨v,hv⟩ := C.pull.surjective C.mem (C.unitNormal x)
  have he := C.covector_eq v
  rw [hz,zero_mul,covector,ContinuousLinearMap.comp_apply,hv,location,Function.comp_apply,
    Function.comp_apply,unitNormal,C.rep.eval C.rep.source C.rep.mem,h.unit] at he
  norm_num at he

theorem second (i k : Fin 3) :
    h.k (C.ψ x) (C.basis i) (C.basis k) = C.covector (axis 0) *
      (fderiv ℝ (fderiv ℝ f) x (axis i) (axis k) + conormal (fderiv ℝ f x)
        (christoffel G (graph f x) (directE (fderiv ℝ f x) i) (directE (fderiv ℝ f x) k))) := by
  have hd := h.derivative_chart C.regular.self_of_nhds C.rep (axis i)
  dsimp only at hd
  rw [C.basis_dir,C.basis_dir,h.k_apply,← C.rep.eval C.rep.source C.rep.mem,C.tangent,
    dir,hd]
  change -C.A (C.location x) (fderiv ℝ C.unitNormal x (axis i) +
    christoffel C.A (C.location x) (fderiv ℝ C.location x (axis i)) (C.unitNormal x))
    (pushed C.φ f k x) = _
  rw [Graph.metric_pair C.rep.metric C.rep.mem C.location_diff C.normal_diff
    (pushed_diff C.pull C.mem C.height k) (C.orthogonal_near k)]
  have he : fderiv ℝ C.location x (axis i) = pushed C.φ f i x := C.derivative _
  rw [he]
  have hp := pushed_deriv C.pull C.mem C.height i k
  rw [← C.location_eq] at hp
  rw [hp]
  change C.covector (_ • axis 0 + _) = _
  rw [map_add,map_smul,smul_eq_mul,C.covector_eq (christoffel _ _ _ _)]
  ring

theorem equation (hm : Initial.trace h.spatial h.k (C.ψ x) = 0) :
    Graph.directEquation G f x := by
  rw [Initial.trace_components _ _ C.basis,C.inverseGram] at hm
  apply mul_left_cancel₀ C.factor_ne
  rw [mul_zero,← hm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [C.second]
  exact mul_left_comm _ _ _

end Curvature.Registration.HitTangency.Surface
