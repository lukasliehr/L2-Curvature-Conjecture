import Curvature.Geometry.OpticalBasic.Forms

/-!
# Increasing spatial normal and the opposite sign convention

Part (6) of `st:geometry:optical-basic`. Compute the inverse
length of the restricted spatial gradient before reversing
the normal. The trace uses an arbitrary orthonormal screen basis.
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


def increasingLapse (t : I) (x : M) :=
  let v := gradient S (a.h t) (fun y => f.u (t,y)) x
  (Real.sqrt (a.h t x v v))⁻¹

def increasingNormal (t : I) : TangentField E M :=
  f.increasingLapse t • gradient S (a.h t) (fun y => f.u (t,y))

theorem increasing_lapse (hp : p ∈ U) : f.increasingLapse p.1 p.2 = f.b p := by
  have hh := (f.length hp).1
  rw [f.spatialGradient_leaf hp] at hh
  obtain ⟨t,x⟩ := p
  rw [a.metric_apply] at hh
  simp only [mul_zero,zero_add] at hh
  exact congrArg Inv.inv hh

theorem increasing_normal (hp : p ∈ U) :
    f.increasingNormal p.1 p.2 = -f.leafN p.1 p.2 := by
  let v := gradient S (a.h p.1) (fun y => f.u (p.1,y)) p.2
  change f.increasingLapse p.1 p.2 • v = -((-f.b p) • v)
  rw [f.increasing_lapse hp,neg_smul,neg_neg]

theorem increasing_derivative (hp : p ∈ U) (v : TangentSpace S p.2) :
    (a.riemannian p.1 p.1.property).toSmoothMetric.vectorDerivative
      (f.increasingNormal p.1) p.2 v =
    -(a.riemannian p.1 p.1.property).toSmoothMetric.vectorDerivative
      (f.leafN p.1) p.2 v := by
  classical
  obtain ⟨t,x⟩ := p
  let X : TangentField E M := Function.update (fun _ => 0) x v
  have hx : X x = v := Function.update_self _ _ _
  let g := (a.riemannian t t.property).toSmoothMetric
  have ho : IsOpen ((fun y : M => (t,y)) ⁻¹' U) :=
    f.isOpen.preimage (leaf_smooth (E := E) (M := M) t).continuous
  have hn := ho.mem_nhds (show x ∈ (fun y => (t,y)) ⁻¹' U from hp)
  have he : ∀ᶠ y in 𝓝 x, f.increasingNormal t y =
      ((fun _ : M => (-1:ℝ)) • f.leafN t) y := by
    filter_upwards [hn] with y hy
    exact (f.increasing_normal (p := (t,y)) hy).trans (neg_one_smul ℝ _).symm
  have hh := g.cov_congr (X := X) (p := x) rfl he
  rw [g.cov_leibniz X (((f.smooth_leafN t).contMDiffAt hn).mdifferentiableAt (by simp))
    mdifferentiableAt_const,act,mvfderiv_const,zero_apply,zero_smul,zero_add,neg_one_smul,
    SmoothMetric.cov,SmoothMetric.cov,hx] at hh
  exact hh

def increasingTheta (p : I × M) (x y : (f.screen.fibre p).plane) :=
  a.h p.1 p.2 ((a.riemannian p.1 p.1.property).toSmoothMetric.vectorDerivative
    (f.increasingNormal p.1) p.2 (x.val : ℝ × E).2) (y.val : ℝ × E).2

theorem increasing_theta (hp : p ∈ U) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    f.increasingTheta p x y = -bilinear (f.theta p) x y := by
  letI := tangent_finite A p
  rw [increasingTheta,f.increasing_derivative hp,map_neg,neg_apply,f.theta_apply hp]

theorem chi_increasing (hp : p ∈ U) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.chi p) x y = -f.increasingTheta p x y -
      a.second p.1 p.2 (x.val : ℝ × E).2 (y.val : ℝ × E).2 := by
  letI := tangent_finite A p
  rw [f.chi_eq hp,f.increasing_theta hp,neg_neg]

theorem tau_increasing {ι : Type*} [Fintype ι] [DecidableEq ι] (hp : p ∈ U)
    {e : Basis ι ℝ (f.screen.fibre p).plane} (he : Observer.OrthoFrame (f.screen.fibre p).gamma e) :
    f.tau p = -(∑ i, f.increasingTheta p (e i) (e i)) -
      ∑ i, a.second p.1 p.2 ((e i).val : ℝ × E).2 ((e i).val : ℝ × E).2 := by
  letI := tangent_finite A p
  rw [(f.screen_sums hp he).1]
  simp only [f.chi_increasing hp,Finset.sum_sub_distrib,Finset.sum_neg_distrib]

end Curvature.Optical.Phase
