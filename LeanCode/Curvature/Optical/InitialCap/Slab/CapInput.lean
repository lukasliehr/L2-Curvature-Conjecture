import Curvature.Optical.BoundaryOptics.Mass
import Curvature.Optical.Bootstrap.Prefix.Fields
import Curvature.Optical.Hodge.Setting.Lift

/-!
# The signed phase as a boundary input

For Definition `st:fm115-2:assembly-input`. The phase `-U` of a closed optical datum over all of
`ℝ³` is an input of `st:fd096-3:boundary-optics`, since `TU = -|∇U|`. Both records compute their
fields with the one-sided derivatives of the closed slab in Cartesian coordinates. Hence the null
lapse, the normal, the second form, the null second form on tangent vectors, the coefficients `d`,
`ν` and the trace agree at every point, the caps included.
-/

open Filter Function Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open Angular (Space)
open BoundaryOptics (Input slab spatial grad dx diff identity_atlas scalar_chart)
open Chart (Form Lin)
open NormalFoliation
open Sharp (X)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

local notation "S" => 𝓘(ℝ,Space)
local notation "ξ" => OpenPartialHomeomorph.refl Space

/-- The covariant derivative in the closed slab uses only the values on the slab. -/
theorem BoundaryOptics.Input.cov_eqOn {s : ℝ} (I : Input s) {Y Y' : ℝ × Space → ℝ × Space}
    {z : ℝ × Space} (h : EqOn Y Y' (slab s)) (hz : z ∈ slab s) : I.cov Y z = I.cov Y' z := by
  rw [Input.cov,Input.cov,fderivWithin_congr h (h hz),h hz]

namespace ClosedData

variable {s : ℝ} (d : ClosedData 0 s Space Space) {z : ℝ × Space}

/-- The spatial gradient of the phase as a vector of `ℝ³`. -/
def spaceGrad (z : ℝ × Space) : Space := d.gradU z

/-- The spatial normal `b∇U` as a vector of `ℝ³`. -/
def spaceNormal (z : ℝ × Space) : Space := (d.V z).2

theorem spatialIn_cartesian : d.ambient.spatialIn ξ = spatial d.ambient :=
  funext fun z => scalar_chart (d.ambient.h z.1) z.2

section Full
variable (full : cylinder 0 s Space ⊆ d.Ω)

include full in
theorem phase_extends (hz : z ∈ slab s) : Coarea.ExtendsAt ∞ (slab s) z d.U :=
  d.phase_ext ξ identity_atlas z ⟨hz,full hz⟩ (mem_univ _)

include full in
theorem grad_neg (hz : z ∈ slab s) :
    grad d.ambient (fun y => -d.U y) z = -d.spaceGrad z := by
  have hd : DifferentiableWithinAt ℝ d.U (slab s) z :=
    ((d.phase_extends full hz).regular hz).differentiableWithinAt (by simp)
  have h : dx s (fun y => -d.U y) z = -(fderiv ℝ (fun x => d.U (z.1,x)) z.2) := by
    rw [dx,diff,fderivWithin_fun_neg (unique d.lt z hz),ContinuousLinearMap.neg_comp,
      (slice_fderiv (z := z) hz.1 hd).fderiv]
  rw [BoundaryOptics.grad,h,map_neg]
  refine congrArg Neg.neg ?_
  change _ = gradient S (d.ambient.h z.1) (fun x => d.U (z.1,x)) z.2
  rw [gradient,mvfderiv,mfderiv_eq_fderiv]
  rfl

/-- The increasing phase `-U` on the normal product of the datum. -/
def capInput : Input s where
  pos := d.lt
  a := d.ambient
  vacuum := d.interior.vacuum
  positive z hz := d.positive z.1 hz.1 z.2
  metric := d.riemannian
  n_ext z hz := d.lapse_ext ξ identity_atlas z hz (mem_univ _)
  h_ext z hz := by
    have h := d.spatial_ext ξ identity_atlas z hz (mem_univ _)
    rwa [spatialIn_cartesian] at h
  u z := -d.U z
  u_ext _ hz := (d.phase_extends full hz).neg hz
  eikonal z hz := by
    have hl := d.length ⟨hz,full hz⟩
    have hn : spatial d.ambient z (-d.spaceGrad z) (-d.spaceGrad z) =
        d.ambient.h z.1 z.2 (d.gradU z) (d.gradU z) := by
      rw [map_neg,map_neg,neg_apply,neg_neg]
      rfl
    rw [d.grad_neg full hz,hn,hl,derivWithin.fun_neg,mul_neg]
    rfl

theorem capInput_a : (d.capInput full).a = d.ambient := rfl

theorem capInput_b (hz : z ∈ slab s) : (d.capInput full).b z = d.b z := by
  have h : (d.capInput full).Tu z = -d.TU z := by
    rw [(d.capInput full).time_eq hz]
    change (d.ambient.n z)⁻¹ * derivWithin (fun t => -d.U (t,z.2)) (Icc 0 s) z.1 = _
    rw [derivWithin.fun_neg,mul_neg]
    rfl
  rw [Input.b,h,inv_neg]
  rfl

theorem capInput_N (hz : z ∈ slab s) : (d.capInput full).N z = d.spaceNormal z := by
  rw [Input.N,d.capInput_b full hz]
  change (-d.b z) • grad d.ambient (fun y => -d.U y) z = d.b z • d.spaceGrad z
  rw [d.grad_neg full hz,neg_smul,smul_neg,neg_neg]

theorem capInput_regular (hz : z ∈ slab s) : (d.capInput full).regular z := by
  intro h
  have hp := d.length_pos ⟨hz,full hz⟩
  have hg : grad d.ambient (fun y => -d.U y) z = 0 := by
    change (spatial d.ambient z).inverse (dx s (d.capInput full).u z) = 0
    rw [h,map_zero]
  rw [d.grad_neg full hz,neg_eq_zero] at hg
  have h₀ : d.ambient.h z.1 z.2 (d.gradU z) (d.gradU z) = 0 := by
    change spatial d.ambient z (d.spaceGrad z) (d.spaceGrad z) = 0
    rw [hg,map_zero]
  rw [h₀,Real.sqrt_zero] at hp
  exact lt_irrefl _ hp

/-! ### The connection and the second form -/

theorem metricIn_cartesian : d.metricIn ξ = (d.capInput full).G := by
  funext z
  rw [metricIn,spatialIn_cartesian]
  rfl

theorem Γ_cartesian : d.Γ ξ = (d.capInput full).Γ := by
  funext z
  rw [Γ,metricIn_cartesian d full]
  rfl

theorem covIn_cartesian (Y : ℝ × Space → ℝ × Space) :
    d.covIn ξ Y = (d.capInput full).cov Y := by
  funext z
  rw [covIn,Γ_cartesian d full]
  rfl

theorem TIn_cartesian : d.TIn ξ = (d.capInput full).T := by
  funext z
  change (((d.ambient.n z)⁻¹,0) : ℝ × Space) = (d.ambient.n z)⁻¹ • ((1,0) : ℝ × Space)
  simp

theorem kIn_cartesian (z : ℝ × Space) : d.kIn ξ z = (d.capInput full).k z := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [kIn_apply,metricIn_cartesian d full,covIn_cartesian d full,TIn_cartesian d full]
  rfl

theorem k_cartesian (z : ℝ × Space) (u v : Space) :
    d.k z u v = (d.capInput full).k z u v := by
  rw [← kIn_cartesian d full]
  change d.kIn ξ (z.1,z.2) (mfderiv S S id z.2 u) (mfderiv S S id z.2 v) = _
  rw [mfderiv_id]
  rfl

theorem VIn_cartesian (hz : z ∈ slab s) : d.VIn ξ z = (d.capInput full).N z := by
  have h := d.VIn_eq identity_atlas (p := z) ⟨hz,full hz⟩ (mem_univ _)
  change d.VIn ξ z = mfderiv S S id z.2 (d.V z).2 at h
  rw [mfderiv_id] at h
  exact h.trans (d.capInput_N full hz).symm

theorem LIn_cartesian (hz : z ∈ slab s) : d.LIn ξ z = (d.capInput full).L z := by
  change (((d.ambient.n z)⁻¹,d.VIn ξ z) : ℝ × Space) =
    (d.ambient.n z)⁻¹ • ((1,0) : ℝ × Space) + (0,(d.capInput full).N z)
  rw [d.VIn_cartesian full hz]
  simp

theorem B_cartesian (hz : z ∈ slab s) : d.B z = (d.capInput full).B z := by
  change (((d.ambient.n z)⁻¹,0) : ℝ × Space) - (0,d.spaceNormal z) =
    (d.ambient.n z)⁻¹ • ((1,0) : ℝ × Space) - (0,(d.capInput full).N z)
  rw [d.capInput_N full hz]
  simp

/-! ### The coefficients `d` and `ν` -/

theorem delta_q_cartesian (hz : z ∈ slab s) :
    d.delta z = (d.capInput full).delta z ∧ d.q z = (d.capInput full).q z := by
  constructor
  · rw [delta,Input.delta,d.capInput_N full hz]
    exact d.k_cartesian full z _ _
  · rw [(d.capInput full).q_spatial hz,d.capInput_N full hz,q,mvfderiv,mfderiv_eq_fderiv]
    rfl

theorem defect_cartesian (hz : z ∈ slab s) :
    d.defect z = (d.capInput full).defect z ∧ d.nu z = (d.capInput full).nu z := by
  obtain ⟨h₁,h₂⟩ := d.delta_q_cartesian full hz
  constructor
  · rw [defect,Input.defect,Pi.sub_apply,Pi.sub_apply,h₁,h₂]
  · rw [nu,Input.nu,Pi.add_apply,Pi.add_apply,h₁,h₂]

end Full
end ClosedData

/-! ## The null second form on a face -/

namespace Hodge.Geometry

variable {s : ℝ} (G : Geometry s Space Space) (full : ClosedData.cylinder 0 s Space ⊆ G.d.Ω)
  {q : ℝ × X}

theorem ZIn_cartesian (hq : q ∈ ClosedData.cylinder 0 s X) (v : X) :
    G.P.ZIn ξ q v = ((0:ℝ),(G.Z q v : Space)) := by
  rw [G.P.ZIn_apply identity_atlas (G.on_face hq) (mem_univ _)]
  change ((0:ℝ),(mfderiv S S id (G.x q) (G.Z q v) : Space)) = _
  rw [mfderiv_id]
  rfl

theorem tangent_zero (hq : q ∈ ClosedData.cylinder 0 s X) (v : X) :
    dx s (G.d.capInput full).u (G.Φ q) (G.Z q v) = 0 := by
  have hp : G.Φ q ∈ slab s := ClosedData.mem hq.1
  have h : BoundaryOptics.spatial (G.d.capInput full).a (G.Φ q)
      ((G.d.capInput full).N (G.Φ q)) (G.Z q v) = 0 := by
    rw [G.d.capInput_N full hp]
    exact G.P.V_Z (G.on_face hq) v
  rw [(G.d.capInput full).N_pair hp] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr
    (inv_ne_zero ((G.d.capInput full).Tu_pos hp (G.d.capInput_regular full hp)).ne'))

theorem proj_cap (hq : q ∈ ClosedData.cylinder 0 s X) (v : X) :
    (G.d.capInput full).proj (G.Φ q) (G.Z q v) = G.Z q v :=
  (G.d.capInput full).proj_eq (ClosedData.mem hq.1) (G.tangent_zero full hq v)

theorem chi_cap (hq : q ∈ ClosedData.cylinder 0 s X) (u v : X) :
    bilinear (G.χ q) u v = (G.d.capInput full).chi (G.Φ q) (G.Z q u) (G.Z q v) := by
  have hp : G.Φ q ∈ slab s := ClosedData.mem hq.1
  have hL : (G.d.capInput full).cov (G.d.LIn ξ) (G.Φ q) =
      (G.d.capInput full).cov (G.d.capInput full).L (G.Φ q) :=
    (G.d.capInput full).cov_eqOn (fun _ hy => G.d.LIn_cartesian full hy) hp
  rw [G.chi_chart identity_atlas hq (mem_univ _),G.d.chiIn_apply,
    G.proj_Z identity_atlas hq (mem_univ _),G.proj_Z identity_atlas hq (mem_univ _),
    G.ZIn_cartesian hq,G.ZIn_cartesian hq,G.d.metricIn_cartesian full,
    G.d.covIn_cartesian full,Input.chi_apply,G.proj_cap full hq,G.proj_cap full hq,← hL]
  rfl

/-- The trace over the section is the trace of the projected spatial form. -/
theorem tau_cap (hq : q ∈ ClosedData.cylinder 0 s X) : G.τ q = (G.d.capInput full).tau (G.Φ q) := by
  obtain ⟨e,he⟩ := G.ortho hq
  have hp : G.Φ q ∈ slab s := ClosedData.mem hq.1
  have hr := G.d.capInput_regular full hp
  let L : X →ₗ[ℝ] (G.d.capInput full).plane (G.Φ q) :=
    (G.Z q).toLinearMap.codRestrict _ (G.tangent_zero full hq)
  have hi : Injective L := fun x y h =>
    G.P.immersion q (G.on_face hq) (congrArg Subtype.val h)
  have hf : finrank ℝ X = finrank ℝ ((G.d.capInput full).plane (G.Φ q)) := by
    have hn : (dx s (G.d.capInput full).u (G.Φ q)).toLinearMap ≠ 0 := fun h =>
      hr (ContinuousLinearMap.coe_injective h)
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hn
    have h₃ : finrank ℝ Space = 3 := finrank_euclideanSpace_fin
    have h₂ : finrank ℝ X = 2 := finrank_euclideanSpace_fin
    change finrank ℝ ((G.d.capInput full).plane (G.Φ q)) + 1 = finrank ℝ Space at h
    omega
  let A : X ≃ₗ[ℝ] (G.d.capInput full).plane (G.Φ q) := LinearEquiv.ofBijective L
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mp hi⟩
  have ho : Observer.OrthoFrame ((G.d.capInput full).gamma (G.Φ q)) (e.map A) := fun i j => by
    rw [Basis.map_apply,Basis.map_apply]
    exact he i j
  rw [τ,G.tr_eq hq he,((G.d.capInput full).screen_contractions hp hr ho).1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Basis.map_apply]
  exact G.chi_cap full hq _ _

end Hodge.Geometry

/-! ## The trace and the mass of a branch -/

namespace Bootstrap.Branch

open Angular (Sphere)
open Angular.Frequency (Sign)
variable {K₀ s : ℝ} {σ : Sign} {w₀ : Sphere} (B : Branch K₀ s σ w₀)

theorem tauIn_cap : EqOn (B.d.tauIn ξ) (B.d.capInput B.full).tau (slab s) := by
  rintro ⟨t,x⟩ ht
  obtain ⟨⟨z,y⟩,hy⟩ := (B.slice_bijective ht.1).2 x
  change B.x (t,z,y) = x at hy
  subst hy
  have hq : ((t,y) : ℝ × X) ∈ ClosedData.cylinder 0 s X := ClosedData.mem ht.1
  have h := B.d.tau_coordinates identity_atlas ((B.geometry z).mem hq) (mem_univ _)
  exact h.symm.trans (((B.geometry z).tau_lift hq).symm.trans ((B.geometry z).tau_cap B.full hq))

theorem mass_cap (z : ℝ) {q : ℝ × X} (hq : q ∈ ClosedData.cylinder 0 s X) :
    B.mass z q = (B.d.capInput B.full).mass ((B.geometry z).Φ q) := by
  have hp : (B.geometry z).Φ q ∈ slab s := ClosedData.mem hq.1
  have hB : (B.d.B ((B.geometry z).Φ q) : ℝ × Space) =
      (B.d.capInput B.full).B ((B.geometry z).Φ q) := B.d.B_cartesian B.full hp
  change fderivWithin ℝ (B.d.tauIn ξ) (slab s) ((B.geometry z).Φ q)
      (B.d.B ((B.geometry z).Φ q)) -
    B.d.nu ((B.geometry z).Φ q) * (B.geometry z).τ q = _
  rw [Input.mass,fderivWithin_congr B.tauIn_cap (B.tauIn_cap hp),
    (B.d.defect_cartesian B.full hp).2,(B.geometry z).tau_cap B.full hq]
  exact congrArg (fun v => fderivWithin ℝ (B.d.capInput B.full).tau (slab s)
    ((B.geometry z).Φ q) v - _) hB

end Bootstrap.Branch
end Curvature.Optical
