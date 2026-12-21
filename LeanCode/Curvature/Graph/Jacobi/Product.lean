import Curvature.Graph.Jacobi.Basic

/-!
# The conormal factor and the exact label contraction

In `st:graph-a:jacobi` orthogonality leaves just one normalizing
factor. The unnormalized second-form expression in product
coordinates uses no derivatives of the target chart.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.Jacobi

open Sobolev (axis)
open NormalFoliation (time space k sliceGamma)
open RicciCoordinates (Mat)
local notation "b₀" => Initial.basis
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,Param)


variable {G : MetricField} {Z : WaveMap} {F : Param → Chart.Form Param}
    {O : Set Einstein.X} {V W : Set Param} {n : Param → ℝ} {h : Param → Chart.Form X}
    {z : Param} {x : X} {p : Slope} {H : Hess}
    (P : Chart.MetricPullbackOn Z F G V V O) (B : NormalFoliation.Block W n h F)

include P

theorem normal_push (hz : z ∈ V) (hp : (induced G Z z p).PosDef) (u : Param) :
    G (Z z) (normal G Z z p) (fderiv ℝ Z z u) = multiplier G Z z p * row p u := by
  let L := ((G (Z z) (normal G Z z p)).comp (fderiv ℝ Z z)).comp
    Einstein.spacetime.symm.toContinuousLinearMap
  have he (i : Fin 3) : L (directE p i) = 0 := by
    change G (Z z) (normal G Z z p)
      (fderiv ℝ Z z (Einstein.spacetime.symm (Einstein.spacetime (p (axis i),axis i)))) = 0
    rw [ContinuousLinearEquiv.symm_apply_apply,← lift_apply,push_tangent]
    exact normal_orthogonal P.target (P.mapsTo hz) hp i
  have hh := annihilator L he (Einstein.spacetime u)
  have ht : L (axis 0) = multiplier G Z z p := by
    rw [← Einstein.spacetime_time]
    simp only [L,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [ht,conormal,Einstein.spacetime_apply,Einstein.point_time,Einstein.spacePart_point] at hh
  exact (congrArg (fun v => G (Z z) (normal G Z z p) (fderiv ℝ Z z v))
    (Einstein.spacetime.symm_apply_apply u).symm).trans hh

theorem contraction_formula (hz : z ∈ V) (hp : (induced G Z z p).PosDef) (Q : Hess) :
    jetMean G Z z p Q = multiplier G Z z p * contraction F z p Q := by
  rw [jetMean,contraction,induced_eq P hz,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← push_second P hz,normal_push P hz hp,map_add,map_smul,row_time,
    smul_eq_mul,mul_one,secondIn_apply,mul_left_comm]

theorem near_positive (hz : z ∈ V) (hp : (induced G Z z p).PosDef) :
    ∀ᶠ q in 𝓝 p, (induced G Z z q).PosDef := by
  let m : Slope → {A : Mat 3 // A.IsSymm} := fun q =>
    ⟨induced G Z z q,Matrix.IsSymm.ext (fun i j => P.target.symm _ (P.mapsTo hz) _ _)⟩
  have hs : ContinuousAt m p := by
    apply tendsto_subtype_rng.mpr
    exact (induced_smooth P.target P.source.isOpen P.smooth P.mapsTo hz (p := p)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  exact hs.preimage_mem_nhds ((Symmetric.isOpen_posDef (Fin 3)).mem_nhds (x := m p) hp)

include B

theorem induced_entry (hz : z ∈ V) (hw : z ∈ W) (p : Slope) (i j : Fin 3) :
    induced G Z z p i j = -(n z)^2 * p (axis i) * p (axis j) + h z (axis i) (axis j) := by
  rw [induced_eq P hz,Chart.gram_apply,basis_axis,basis_axis]
  exact B.block z hw (lift p (axis i)) (lift p (axis j))

omit P in
theorem gram_zero (hw : z ∈ W) : Chart.gram (inducedForm F z 0) b₀ = Chart.gram (h z) b₀ := by
  ext i j
  rw [Chart.gram_apply,Chart.gram_apply]
  exact B.space_space hw _ _

theorem initial_induced (hz : z ∈ V) (hw : z ∈ W) :
    induced G Z z 0 = Chart.gram (h z) b₀ := by
  rw [induced_eq P hz,gram_zero B hw]

theorem time_negative (hz : z ∈ V) (hw : z ∈ W) :
    G (Z z) (timeVector Z z) (timeVector Z z) < 0 := by
  rw [timeVector,← P.metric _ hz]
  change F z (time X) (time X) < 0
  rw [B.time_time hw]
  exact neg_neg_of_pos (sq_pos_of_pos (B.positive _ hw))

theorem time_coefficient (hz : z ∈ V) (hw : z ∈ W) : multiplier G Z z 0 = -n z := by
  have hp (j : Fin 3) : G (Z z) (tangent Z z 0 j) (timeVector Z z) = 0 := by
    rw [← push_tangent,timeVector,← P.metric z hz]
    exact B.space_time hw _
  have ht : projected G Z z 0 = timeVector Z z := by
    simp [projected,tangential,hp]
  have h₀ : G (Z z) (timeVector Z z) (timeVector Z z) = -(n z)^2 :=
    (P.metric _ hz _ _).symm.trans (B.time_time hw)
  rw [multiplier,normal,ht,h₀,neg_neg,Real.sqrt_sq (B.positive _ hw).le,map_smul,
    smul_apply,smul_eq_mul,h₀]
  have := B.positive _ hw
  field_simp

theorem slice_formula (hz : z ∈ V) (hw : z ∈ W) (hp : (induced G Z z 0).PosDef) :
    jetMean G Z z 0 0 = NormalFoliation.mean h (k n F) z := by
  rw [contraction_formula P hz hp,time_coefficient P B hz hw,contraction,gram_zero B hw,
    B.mean_coordinates hw b₀,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]
  apply congrArg (_ * ·)
  have he : lift 0 = NormalFoliation.spaceL X := rfl
  rw [secondIn_apply,he,NormalFoliation.spaceL_apply,NormalFoliation.spaceL_apply,
    B.gamma_space_space hw,row_apply]
  simp only [zero_apply,zero_add,sub_zero,space,NormalFoliation.normal,time,
    Prod.fst_sub,Prod.smul_fst,smul_eq_mul]
  have := B.positive _ hw
  rw [basis_axis,basis_axis]
  field_simp
  simp

end Curvature.Graph.Jacobi
