import Curvature.Optical.BoundaryOptics.Lapse

/-!
# The projected spatial Hessian at the caps

For `st:fd096-3:boundary-optics`, restrict the lower Koszul formula to
three spatial arguments. The derivative of the factor b drops out when
the second argument lies in the kernel of the restricted phase.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.BoundaryOptics.Input

open NormalFoliation Coarea ClosedData
open Chart (Form Lin)

variable {c : ℝ} (d : Input c) {z : Z}

def proj (z : Z) : Lin X X :=
  ContinuousLinearMap.id ℝ X - (spatial d.a z (d.N z)).smulRight (d.N z)

def chi (z : Z) : Form X :=
  (d.second d.L z).bilinearComp (d.proj z) (d.proj z)

theorem proj_apply (z : Z) (v : X) :
    d.proj z v = v - spatial d.a z (d.N z) v • d.N z := rfl

theorem proj_ext (hz : z ∈ slab c) (hr : d.regular z) :
    ExtendsAt ∞ (slab c) z d.proj := by
  let R : Lin (Lin X ℝ) (Lin X (Lin X X)) := ContinuousLinearMap.smulRightL ℝ X X
  have hn := d.N_ext hz hr
  have hh := ((d.h_ext z hz).clm_apply hn hz).smooth_comp hz R.contDiff
  have hi : ExtendsAt ∞ (slab c) z (fun _ => ContinuousLinearMap.id ℝ X) :=
    ⟨_,univ,isOpen_univ,mem_univ _,contDiffOn_const,fun _ _ => rfl⟩
  exact hi.sub (hh.clm_apply hn hz) hz

theorem chi_ext (hz : z ∈ slab c) (hr : d.regular z) :
    ExtendsAt ∞ (slab c) z d.chi :=
  (d.second_ext hz (d.L_ext hz hr)).bilinearComp (d.proj_ext hz hr) (d.proj_ext hz hr) hz

theorem N_pair (hz : z ∈ slab c) (v : X) :
    spatial d.a z (d.N z) v = -d.b z * dx c d.u z v := by
  rw [N, map_smul, smul_apply, smul_eq_mul, d.grad_pair hz]

theorem proj_mem (hz : z ∈ slab c) (hr : d.regular z) (v : X) :
    dx c d.u z (d.proj z v) = 0 := by
  have hh := d.N_pair hz (d.proj z v)
  rw [proj_apply, map_sub, map_smul, smul_eq_mul, d.N_unit hz hr, mul_one, sub_self] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (neg_ne_zero.mpr (inv_ne_zero (d.Tu_pos hz hr).ne'))

theorem G_space (z : Z) (u v : X) :
    d.G z (space u) (space v) = spatial d.a z u v := by
  simp [G, productForm_apply, space]

theorem G_deriv (hz : z ∈ slab c) (u v w : X) :
    fderivWithin ℝ d.G (slab c) z (space u) (space v) (space w) =
      fderiv ℝ (slice (spatial d.a) z.1) z.2 u v w := by
  have hh := slice_fderiv (z := z) hz.1
    (((d.h_ext z hz).regular hz).differentiableWithinAt (by simp))
  have hg := slice_fderiv (z := z) hz.1
    (((d.G_ext hz).regular hz).differentiableWithinAt (by simp))
  have he : (fun y => d.G (z.1,y) (space v) (space w)) =
      (fun y => spatial d.a (z.1,y) v w) := funext fun _ => d.G_space _ _ _
  have h₁ := Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hg (space v)) (space w)
  have h₂ := Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hh v) w
  rw [he] at h₁
  unfold slice
  rw [hh.fderiv]
  exact DFunLike.congr_fun (h₁.unique h₂) u

theorem Γ_space (hz : z ∈ slab c) (u v w : X) :
    d.G z (d.Γ z (space u) (space v)) (space w) =
      spatial d.a z (sliceGamma (spatial d.a) z u v) w := by
  change d.G z ((d.G z).inverse
    (Chart.koszul (fderivWithin ℝ d.G (slab c) z) (space u) (space v))) (space w) = _
  rw [(d.G_inv hz).self_apply_inverse, sliceGamma, Chart.christoffel_apply,
    Chart.koszul_apply, d.G_deriv hz, d.G_deriv hz, d.G_deriv hz]
  exact congrArg (fun l : X →L[ℝ] ℝ => l w) ((d.inv hz).self_apply_inverse
    (Chart.koszul (fderiv ℝ (slice (spatial d.a) z.1) z.2) u v)).symm

theorem slice_metric (hz : z ∈ slab c) :
    Chart.IsMetricOn (slice (spatial d.a) z.1) univ := by
  have he : Atlas.coefficients (OpenPartialHomeomorph.refl X) (d.a.h z.1) =
      slice (spatial d.a) z.1 := funext fun x => scalar_chart _ x
  rw [← he]
  exact (d.metric z.1 hz.1).chart_metric identity_atlas

theorem N_deriv (hz : z ∈ slab c) (hr : d.regular z) (u v : X) (hv : dx c d.u z v = 0) :
    spatial d.a z (fderiv ℝ (slice d.N z.1) z.2 u) v +
      spatial d.a z (sliceGamma (spatial d.a) z u (d.N z)) v =
      -d.b z * sliceHessian (slice (spatial d.a) z.1) (slice d.u z.1) z.2 u v := by
  let h := slice (spatial d.a) z.1
  let n := slice d.N z.1
  let b := slice d.b z.1
  let f := slice d.u z.1
  have hH := slice_fderiv (z := z) hz.1
    (((d.h_ext z hz).regular hz).differentiableWithinAt (by simp))
  have hN := slice_fderiv (z := z) hz.1
    (((d.N_ext hz hr).regular hz).differentiableWithinAt (by simp))
  have hB := slice_fderiv (z := z) hz.1
    (((d.b_ext hz hr).regular hz).differentiableWithinAt (by simp))
  have hF := slice_fderiv (z := z) hz.1
    (((d.dx_ext hz).regular hz).differentiableWithinAt (by simp))
  have hf : fderiv ℝ f = slice (dx c d.u) z.1 := funext fun x =>
    d.slice_eq (z := (z.1,x)) (mem hz.1)
  have he : (fun y => h y (n y)) = fun y => (-b y) • fderiv ℝ f y := by
    funext y
    rw [hf]
    exact ContinuousLinearMap.ext (d.N_pair (z := (z.1,y)) (mem hz.1))
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z.2 := by rw [hf]; exact hF.differentiableAt
  have hl := congrArg (fun g : X → X →L[ℝ] ℝ => fderiv ℝ g z.2 u v) he
  have hc := (d.slice_metric hz).compatible (x := z.2) (mem_univ _) u (d.N z) v
  have hd₁ : DifferentiableAt ℝ h z.2 := hH.differentiableAt
  have hd₂ : DifferentiableAt ℝ n z.2 := hN.differentiableAt
  have hd₃ : DifferentiableAt ℝ b z.2 := hB.differentiableAt
  have hneg : DifferentiableAt ℝ (fun y => -b y) z.2 := hd₃.neg
  have hzero : fderiv ℝ f z.2 v = 0 := by rw [hf]; exact hv
  have hnv : h z.2 (n z.2) (Chart.christoffel h z.2 u v) =
      -b z.2 * fderiv ℝ f z.2 (Chart.christoffel h z.2 u v) :=
    DFunLike.congr_fun (congrFun he z.2) _
  change fderiv ℝ h z.2 u (n z.2) v = h z.2 (Chart.christoffel h z.2 u (n z.2)) v +
    h z.2 (n z.2) (Chart.christoffel h z.2 u v) at hc
  simp only [(hd₁.hasFDerivAt.clm_apply hd₂.hasFDerivAt).fderiv,
    fderiv_fun_smul hneg hd, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, hzero, mul_zero, add_zero, hc, hnv] at hl
  change h z.2 (fderiv ℝ n z.2 u) v + h z.2 (Chart.christoffel h z.2 u (n z.2)) v =
    -b z.2 * sliceHessian h f z.2 u v
  rw [sliceHessian_apply]
  linarith only [hl]

end Curvature.Optical.BoundaryOptics.Input
