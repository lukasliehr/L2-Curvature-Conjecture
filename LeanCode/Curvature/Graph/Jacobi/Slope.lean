import Curvature.Graph.Jacobi.Product

/-!
# The two spatial slots of the Jacobi differential

For `st:graph-a:jacobi` differentiate on the line (tp,tQ) at fixed
spacetime point. The inverse induced matrix is even along this
line. The time entries of both mixed Christoffel terms vanish
at the initial slice.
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

private theorem slope_line (p : Slope) (v : X) :
    HasDerivAt (fun t : ℝ => lift (t • p) v) (p v • time X) 0 := by
  have hh := ((hasDerivAt_id' (0:ℝ)).smul_const (p v • time X)).const_add (space v)
  simpa only [one_mul,smul_smul,smul_eq_mul,lift_split,smul_apply] using hh

include B in
theorem second_derivative (hw : z ∈ W) (hn : ∀ v, fderiv ℝ n z (space v) = 0)
    (p : Slope) (Q : Hess) (u v : X) :
    HasDerivAt (fun t : ℝ => secondIn F z (t • p) (t • Q) u v)
      (Q u v - p (sliceGamma h z u v)) 0 := by
  let γ := Chart.christoffel F z
  let c (t : ℝ) := γ (lift (t • p) u) (lift (t • p) v)
  let c' := γ (p u • time X) (space v) + γ (space u) (p v • time X)
  have hc : HasDerivAt c c' 0 := by
    have hh := (γ.hasFDerivAt.comp_hasDerivAt 0 (slope_line p u)).clm_apply (slope_line p v)
    simp only [Function.comp_apply,zero_smul] at hh
    exact hh
  have he : c'.1 = 0 := by
    simp only [c',γ,map_smul,smul_apply,B.ambient.christoffel_symm hw (space u) (time X),
      B.gamma_time_space hw,hn,zero_smul,zero_sub,Prod.fst_add,Prod.smul_fst,Prod.fst_neg]
    simp [space]
  have h₀ : (c 0).2 = sliceGamma h z u v := by
    have hh : lift (0:Slope) = NormalFoliation.spaceL X := rfl
    simp only [c,γ,zero_smul,hh,NormalFoliation.spaceL_apply,B.gamma_space_space hw,
      NormalFoliation.normal,Prod.snd_sub,Prod.smul_snd]
    simp [space,time]
  have hx := (ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt.comp_hasDerivAt 0 hc
  have hy := (p.comp (ContinuousLinearMap.snd ℝ ℝ X)).hasFDerivAt.comp_hasDerivAt 0 hc
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const (Q u v)).add
    (hx.sub ((hasDerivAt_id' (0:ℝ)).mul hy))
  simp only [ContinuousLinearMap.comp_apply,show ∀ x, ContinuousLinearMap.fst ℝ ℝ X x = x.1 from fun _ => rfl,
    show ∀ x, ContinuousLinearMap.snd ℝ ℝ X x = x.2 from fun _ => rfl,Function.comp_apply,he,h₀,one_mul,zero_mul,add_zero,
    zero_sub] at hd
  simpa only [secondIn_apply,row_apply,smul_apply,smul_eq_mul,sub_eq_add_neg] using! hd

private theorem even_derivative {f : ℝ → ℝ} (hd : DifferentiableAt ℝ f 0)
    (he : ∀ t, f (-t) = f t) : HasDerivAt f 0 0 := by
  have hh : HasDerivAt f (deriv f 0) (-(0:ℝ)) := by simpa using hd.hasDerivAt
  have ht := hh.comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  have hv : f ∘ (fun t => -t) = f := funext he
  rw [hv] at ht
  have hh' := ht.unique hd.hasDerivAt
  have hz : deriv f 0 = 0 := by linarith
  simpa only [hz] using hd.hasDerivAt

include P B

theorem inverse_direction (hz : z ∈ V) (hw : z ∈ W)
    (ha : (induced G Z z 0).PosDef) (p : Slope) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => (Chart.gram (inducedForm F z (t • p)) b₀)⁻¹ i j) 0 0 := by
  simp_rw [← induced_eq P hz]
  apply even_derivative
  · have ht : ContDiffAt ℝ ∞ (fun t : ℝ => (z,t • p)) 0 := by fun_prop
    have hi := inverse_smooth P.target P.source.isOpen P.smooth P.mapsTo hz ha
    have hd := (RicciCoordinates.coord i j).contDiff.contDiffAt.comp (z,(0:ℝ) • p)
      (show ContDiffAt ℝ ∞ (fun w : Param × Slope => (induced G Z w.1 w.2)⁻¹)
        (z,(0:ℝ) • p) by simpa using hi)
    exact (hd.comp 0 ht).differentiableAt (by simp)
  · intro t
    have hm : induced G Z z (-t • p) = induced G Z z (t • p) := by
      ext k l
      rw [induced_entry P B hz hw,induced_entry P B hz hw]
      simp only [smul_apply,smul_eq_mul]
      ring
    rw [hm]

theorem contraction_derivative (hz : z ∈ V) (hw : z ∈ W)
    (ha : (induced G Z z 0).PosDef) (hn : ∀ v, fderiv ℝ n z (space v) = 0)
    (p : Slope) (Q : Hess) :
    HasDerivAt (fun t : ℝ => contraction F z (t • p) (t • Q))
      (spatialTerm h z p Q) 0 := by
  unfold contraction spatialTerm
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  have hd := (inverse_direction P B hz hw ha p i j).mul
    (second_derivative B hw hn p Q (axis i) (axis j))
  simpa only [zero_mul,zero_add,zero_smul,gram_zero B hw] using! hd

end Curvature.Graph.Jacobi
