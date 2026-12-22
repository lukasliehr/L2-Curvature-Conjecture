import Curvature.Optical.BoundaryOptics.Hessian

/-!
# The boundary null second form

For `st:fd096-3:boundary-optics`, compute χ by differentiating the
actual generator with the closed ambient connection. The projected
formula on each slice uses only its own scalar Hessian and k.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.BoundaryOptics.Input

open NormalFoliation Coarea ClosedData

variable {c : ℝ} (d : Input c) {z : Z} {p : Interior c}

local notation "ι" => ClosedData.includeInterior
local notation "A" => 𝓘(ℝ,Z)

theorem second_apply (Y : Z → Z) (z : Z) (u v : X) :
    d.second Y z u v = d.G z (d.cov Y z (space u)) (space v) := rfl

theorem cov_apply (Y : Z → Z) (z u : Z) :
    d.cov Y z u = fderivWithin ℝ Y (slab c) z u + d.Γ z u (Y z) := rfl

theorem cov_L (hz : z ∈ slab c) (hr : d.regular z) (u : X) :
    d.cov d.L z (space u) = d.cov d.T z (space u) +
      (space (fderiv ℝ (slice d.N z.1) z.2 u) + d.Γ z (space u) (space (d.N z))) := by
  let Y : Z → Z := fun y => space (d.N y)
  have ht := ((d.T_ext hz).regular hz).differentiableWithinAt (by simp)
  have hy : DifferentiableWithinAt ℝ Y (slab c) z :=
    ((d.spaceN_ext hz hr).regular hz).differentiableWithinAt (by simp)
  have hn := slice_fderiv (z := z) hz.1
    (((d.N_ext hz hr).regular hz).differentiableWithinAt (by simp))
  have hs : fderivWithin ℝ Y (slab c) z (space u) =
      space (fderiv ℝ (slice d.N z.1) z.2 u) := by
    have hh := slice_fderiv (z := z) hz.1 hy
    have he := (spaceL X).hasFDerivAt.comp z.2 hn
    unfold slice
    rw [hn.fderiv]
    exact DFunLike.congr_fun (hh.unique he) u
  rw [cov_apply, cov_apply, show d.L = d.T + Y from rfl, fderivWithin_add
    (unique d.pos z hz) ht hy, add_apply, hs, Pi.add_apply, map_add]
  unfold Y
  abel

theorem chi_apply (z : Z) (u v : X) :
    d.chi z u v = d.G z (d.cov d.L z (space (d.proj z u))) (space (d.proj z v)) := rfl

theorem chi_eq (hz : z ∈ slab c) (hr : d.regular z) (u v : X) :
    d.chi z u v = -d.b z *
      sliceHessian (slice (spatial d.a) z.1) (slice d.u z.1) z.2 (d.proj z u) (d.proj z v) -
        d.k z (d.proj z u) (d.proj z v) := by
  rw [d.chi_apply, d.cov_L hz hr, map_add, add_apply, map_add, add_apply,
    d.G_space, d.Γ_space hz, d.N_deriv hz hr _ _ (d.proj_mem hz hr v)]
  rw [k, Pi.neg_apply, neg_apply, neg_apply, d.second_apply, sub_neg_eq_add, add_comm]

theorem proj_N (hz : z ∈ slab c) (hr : d.regular z) : d.proj z (d.N z) = 0 := by
  rw [d.proj_apply, d.N_unit hz hr, one_smul, sub_self]

theorem proj_eq (hz : z ∈ slab c) {v : X} (hv : dx c d.u z v = 0) : d.proj z v = v := by
  rw [d.proj_apply, d.N_pair hz, hv, mul_zero, zero_smul, sub_zero]

theorem chi_N (hz : z ∈ slab c) (hr : d.regular z) (v : X) :
    d.chi z (d.N z) v = 0 ∧ d.chi z v (d.N z) = 0 := by
  change d.second d.L z (d.proj z (d.N z)) (d.proj z v) = 0 ∧
    d.second d.L z (d.proj z v) (d.proj z (d.N z)) = 0
  simp [d.proj_N hz hr]

theorem proj_interior (p : Interior c) (v : X) :
    (d.phase.screen.fibre p).proj (space v) = space (d.proj (ι p) v) := by
  have ht := d.a.orthogonal p.1 p.2 v
  rw [leaf_deriv] at ht
  let s := d.phase.screen.fibre p
  have ht' : s.flat s.T (space v) = 0 := ht
  have hn : s.flat s.N (space v) = spatial d.a (ι p) (d.N (ι p)) v := by
    change d.a.metric p (d.phase.N p) (space v) = _
    rw [d.N_interior]
    exact d.G_space _ _ _
  rw [Screen.proj_apply, ht', hn, zero_smul, add_zero]
  have hv : s.N = space (d.N (ι p)) := d.N_interior p
  rw [hv, d.proj_apply]
  change space v - spatial d.a (ι p) (d.N (ι p)) v • space (d.N (ι p)) = _
  simp [space]

theorem chi_interior (hp : p ∈ d.region) (u v : X) :
    letI := tangent_finite A p
    bilinear (d.phase.chi p) (space u) (space v) = d.chi (ι p) u v := by
  letI := tangent_finite A p
  have hL := (d.phase.smooth_L.contMDiffAt (d.open_region.mem_nhds hp)).mdifferentiableAt
    (by simp)
  rw [d.phase.chi_apply, d.proj_interior, d.proj_interior, d.chi_apply,
    d.cov_interior hL d.L_interior]
  rfl

/-- Vacuum trace evolution in the interior, expressed with the
incoming generator and the two closed coefficients. -/
theorem mass_interior (hp : p ∈ d.region) :
    act d.phase.Lbar d.phase.tau p - d.nu (ι p) * d.phase.tau p =
      -2 * act d.phase.N d.phase.tau p - d.phase.screen.normSq d.phase.chi p -
        (d.defect (ι p) + d.nu (ι p)) * d.phase.tau p := by
  have hv : d.a.smooth.ricciValue p (d.phase.L p) (d.phase.L p) = 0 := by
    rw [SmoothMetric.ricciValue,d.vacuum p]
    rfl
  have he := d.phase.tau_derivative hp
  rw [hv, d.defect_interior, act, Phase.L, Pi.add_apply, map_add] at he
  rw [act, act, Phase.Lbar, Pi.sub_apply, map_sub]
  linarith only [he]

end Curvature.Optical.BoundaryOptics.Input
