import Curvature.Geometry.Optical
import Curvature.Geometry.OpticalBasic.Null
import Curvature.Geometry.ConnectionCoordinates
import Curvature.Tensor.Derivative

/-!
# Symmetric second forms on the optical screen

Part (3) of `st:geometry:optical-basic`. The time normal has
second form with the timelike minus sign. The null second
form is the scalar Hessian multiplied by the negative lapse.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Phase
open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {U : Set (I × M)}
    (f : Phase a U) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


private theorem chooseField (p : I × M) (v : TangentSpace A p) :
    ∃ X : TangentField (ℝ × E) (I × M), SmoothOn X (chartAt (ℝ × E) p).source ∧ X p = v := by
  have hc := chart_mem_maximalAtlas («I» := A) (n := ∞) p
  let L := Atlas.differential hc (mem_chart_source (ℝ × E) p)
  refine ⟨Atlas.constantField (chartAt (ℝ × E) p) (L v),Atlas.constantField_smooth hc _,?_⟩
  exact (show (mfderiv A A (chartAt (ℝ × E) p) p).IsInvertible from ⟨L, rfl⟩).inverse_apply_self v

theorem hessian_pair (hp : p ∈ U) (v w : TangentSpace A p) :
    Tensor.scalarEquiv _ (Tensor.insert 0 w (Tensor.insert 0 v
      (Tensor.hessian (finBasis ℝ (ℝ × E)) a.smooth f.u p))) =
        a.metric p (a.smooth.vectorDerivative (gradient A a.metric f.u) p v) w := by
  obtain ⟨X,_,rfl⟩ := chooseField p v
  obtain ⟨Y,hY,rfl⟩ := chooseField p w
  have ho := f.isOpen.inter (chartAt (ℝ × E) p).open_source
  have hm : p ∈ U ∩ (chartAt (ℝ × E) p).source := ⟨hp,mem_chart_source _ p⟩
  have hv := (smooth_gradient a.smooth f.isOpen f.smooth).contMDiffAt (f.isOpen.mem_nhds hp)
  have hw := hY.contMDiffAt ((chartAt (ℝ × E) p).open_source.mem_nhds hm.2)
  have H := a.smooth.cov_compatible X (hv.mdifferentiableAt (by simp))
    (hw.mdifferentiableAt (by simp))
  have he : (fun q => a.metric q (gradient A a.metric f.u q) (Y q)) = act Y f.u :=
    funext fun _ => a.smooth.gradient_pairing f.u _ _
  rw [he,a.smooth.gradient_pairing] at H
  rw [Tensor.hessian_apply _ _ ho hm (f.smooth.mono inter_subset_left) X
    (hY.mono inter_subset_right),H]
  exact add_sub_cancel_right _ _

theorem chi_hessian (hp : p ∈ U) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.chi p) x y = -f.b p * Tensor.scalarEquiv _ (Tensor.insert 0 y.val
      (Tensor.insert 0 x.val (Tensor.hessian (finBasis ℝ (ℝ × E)) a.smooth f.u p))) := by
  letI := tangent_finite A p
  obtain ⟨X,_,hx⟩ := chooseField p x.val
  have hh : ∀ᶠ q in 𝓝 p, f.L q = ((fun t => -f.b t) • gradient A a.metric f.u) q :=
    (f.isOpen.eventually_mem hp).mono fun _ hq => f.generator hq
  have he := a.smooth.cov_congr (X := X) (p := p) rfl hh
  have hg := (smooth_gradient a.smooth f.isOpen f.smooth).contMDiffAt (f.isOpen.mem_nhds hp)
  rw [a.smooth.cov_leibniz X (hg.mdifferentiableAt (by simp))
    ((f.smooth_b.neg.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))] at he
  rw [SmoothMetric.cov,SmoothMetric.cov,hx] at he
  rw [f.chi_apply,Screen.proj_eq _ x.property,Screen.proj_eq _ y.property,
    he,map_add,add_apply,map_smul,smul_apply,a.smooth.gradient_pairing,
    f.screen_du hp,smul_zero,zero_add,map_smul,smul_apply,smul_eq_mul,f.hessian_pair hp]

theorem chi_symm (hp : p ∈ U) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.chi p) x y = bilinear (f.chi p) y x := by
  letI := tangent_finite A p
  obtain ⟨X,hX,hx⟩ := chooseField p x.val
  obtain ⟨Y,hY,hy⟩ := chooseField p y.val
  have ho := f.isOpen.inter (chartAt (ℝ × E) p).open_source
  have hm : p ∈ U ∩ (chartAt (ℝ × E) p).source := ⟨hp,mem_chart_source _ p⟩
  rw [f.chi_hessian hp,f.chi_hessian hp,← hx,← hy,
    Tensor.hessian_symm _ _ ho hm (f.smooth.mono inter_subset_left)
      (hX.mono inter_subset_right) (hY.mono inter_subset_right)]

theorem chi_eq (hp : p ∈ U) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.chi p) x y = bilinear (f.theta p) x y -
      a.second p.1 p.2 (x.val : ℝ × E).2 (y.val : ℝ × E).2 := by
  letI := tangent_finite A p
  obtain ⟨X,_,hx⟩ := chooseField p x.val
  have hd := a.smooth.cov_linear_field X (a.T_smooth.mdifferentiable (by simp) p)
    ((f.smooth_N.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)) 1
  simp only [one_smul,SmoothMetric.cov,hx] at hd
  have he (v : (f.screen.fibre p).plane) : ((0:ℝ),(v.val : ℝ × E).2) = v.val :=
    Prod.ext ((horizontal_iff a p v.val).mp v.property.1).symm rfl
  rw [f.chi_apply,theta,f.screen.second_apply,Screen.proj_eq _ x.property,
    Screen.proj_eq _ y.property,L,hd,map_add,add_apply,a.second_apply]
  change _ = _ - -a.metric p (a.smooth.vectorDerivative a.T p (0,(x.val : ℝ × E).2))
    (0,(y.val : ℝ × E).2)
  rw [he x,he y,sub_neg_eq_add,add_comm]

theorem theta_symm (hp : p ∈ U) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.theta p) x y = bilinear (f.theta p) y x := by
  letI := tangent_finite A p
  have hh := f.chi_symm hp x y
  have hk := (embedded a p.1).form_symm p.2 (x.val : ℝ × E).2 (y.val : ℝ × E).2
  rw [f.chi_eq hp,f.chi_eq hp,Data.second,dif_pos p.1.property] at hh
  exact sub_left_inj.mp (hh.trans (congrArg (_ - ·) hk.symm))

end Curvature.Optical.Phase
