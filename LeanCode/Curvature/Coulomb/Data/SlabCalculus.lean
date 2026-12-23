import Curvature.Coulomb.Data.Leaves

/-!
# The connection of a normal product in its coordinates

Calculus for `st:fd042-1:normal-fermi`. All derivatives are taken within the closed slab, so the
formulas hold at the time faces. The Koszul formula on constant vectors for `-n²dt² + h` gives
`∂_t h = -2nk`, `dn = n h(a,·)` and the derivative of a spatial field along T.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.SlabMetric

open Harmonic (X)
open Chart (Form Lin koszul_apply)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)

section Slices

variable {J : Time.Domain} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Event → F} {z : Event}

theorem slab_unique (J : Time.Domain) : UniqueDiffOn ℝ (Slab.side J.carrier X) := by
  obtain ⟨a,ha,b,hb,h⟩ := J.proper
  exact Slab.unique J.connected ⟨a,ha,b,hb,h.ne⟩

theorem slab_differentiable (hf : Slab.Smooth J.carrier f) (hz : z ∈ Slab.side J.carrier X) :
    DifferentiableWithinAt ℝ f (Slab.side J.carrier X) z :=
  hf.smooth.differentiableOn (by simp) z hz

/-- The time derivative at a fixed point of space, one sided at the time faces. -/
theorem time_derivative (hf : Slab.Smooth J.carrier f) (hz : z ∈ Slab.side J.carrier X) :
    HasDerivWithinAt (fun s => f (s,z.2)) (fderivWithin ℝ f (Slab.side J.carrier X) z (1,0))
      J.carrier z.1 := by
  have hc : HasDerivWithinAt (fun s : ℝ => (s,z.2)) ((1:ℝ),(0:X)) J.carrier z.1 :=
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)).hasDerivWithinAt
  have hm : MapsTo (fun s : ℝ => (s,z.2)) J.carrier (Slab.side J.carrier X) :=
    fun s hs => ⟨hs,mem_univ _⟩
  exact (slab_differentiable hf hz).hasFDerivWithinAt.comp_hasDerivWithinAt z.1 hc hm

/-- The derivative along a leaf. -/
theorem space_derivative (hf : Slab.Smooth J.carrier f) (hz : z ∈ Slab.side J.carrier X) (u : X) :
    fderiv ℝ (fun y => f (z.1,y)) z.2 u = fderivWithin ℝ f (Slab.side J.carrier X) z (0,u) := by
  have hc : HasFDerivWithinAt (fun y : X => (z.1,y)) (ContinuousLinearMap.inr ℝ ℝ X) univ z.2 :=
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)).hasFDerivWithinAt
  have hm : MapsTo (fun y : X => (z.1,y)) univ (Slab.side J.carrier X) :=
    fun y _ => ⟨hz.1,mem_univ _⟩
  have h : HasFDerivWithinAt (fun y => f (z.1,y)) ((fderivWithin ℝ f (Slab.side J.carrier X) z).comp
      (ContinuousLinearMap.inr ℝ ℝ X)) univ z.2 :=
    (slab_differentiable hf hz).hasFDerivWithinAt.comp z.2 hc hm
  rw [(hasFDerivWithinAt_univ.mp h).fderiv]
  rfl

end Slices

variable {J : Time.Domain} (P : SlabMetric J) {p : Event}

/-- The derivative of the lapse within the slab. -/
def dn (p : Event) : Event →L[ℝ] ℝ := fderivWithin ℝ P.n P.slab p

/-- The derivative of the spatial metric within the slab. -/
def dh (p : Event) : Event →L[ℝ] Form X := fderivWithin ℝ P.h P.slab p

variable (hp : p ∈ P.slab)
include hp

theorem metric_deriv (U V W : Event) : fderivWithin ℝ P.metric P.slab p U V W =
    -(2 * P.n p * P.dn p U) * V.1 * W.1 + P.dh p U V.2 W.2 := by
  have hu := P.unique p hp
  have hm := (slab_differentiable P.smooth_metric_ext hp).hasFDerivWithinAt
  have hn := (slab_differentiable P.smooth_n hp).hasFDerivWithinAt
  have hh := (slab_differentiable P.smooth_h hp).hasFDerivWithinAt
  have h₁ := (hm.clm_apply (hasFDerivWithinAt_const V p _)).clm_apply
    (hasFDerivWithinAt_const W p _)
  have h₂ := (((hn.pow 2).neg.mul_const V.1).mul_const W.1).add
    ((hh.clm_apply (hasFDerivWithinAt_const V.2 p _)).clm_apply (hasFDerivWithinAt_const W.2 p _))
  have h₃ := h₁.congr_of_eventuallyEq (f₁ := fun q => -(P.n q)^2 * V.1 * W.1 + P.h q V.2 W.2)
    (Eventually.of_forall fun q => (P.metric_apply q V W).symm) (P.metric_apply p V W).symm
  have h := DFunLike.congr_fun (hu.eq h₃ h₂) U
  simp only [_root_.add_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.comp_apply,
    _root_.zero_apply,map_zero,zero_add,_root_.smul_apply,_root_.neg_apply,
    smul_eq_mul] at h
  rw [h,dn,dh]
  ring

/-- The Koszul formula for the coefficients of the connection. -/
theorem Γ_pair (U V W : Event) : P.metric p (P.Γ p U V) W =
    (1/2:ℝ) * (fderivWithin ℝ P.metric P.slab p U V W + fderivWithin ℝ P.metric P.slab p V U W -
      fderivWithin ℝ P.metric P.slab p W U V) := by
  rw [← koszul_apply]
  exact DFunLike.congr_fun ((P.metric_invertible hp).self_apply_inverse _) W

theorem Γ_apply (U V W : Event) : P.metric p (P.Γ p U V) W =
    (1/2:ℝ) * (P.dh p U V.2 W.2 + P.dh p V U.2 W.2 - P.dh p W U.2 V.2) -
      P.n p * (P.dn p U * V.1 * W.1 + P.dn p V * U.1 * W.1 - P.dn p W * U.1 * V.1) := by
  rw [P.Γ_pair hp,P.metric_deriv hp,P.metric_deriv hp,P.metric_deriv hp]
  ring

/-- The derivative of the unit normal is a multiple of `∂_t`. -/
theorem T_deriv (U : Event) :
    fderivWithin ℝ P.T P.slab p U = (-((P.n p)⁻¹)^2 * P.dn p U,0) := by
  have hn := (slab_differentiable P.smooth_n hp).hasFDerivWithinAt
  have h := ((hasDerivAt_inv (P.n_pos hp).ne').comp_hasFDerivWithinAt p hn).prodMk
    (hasFDerivWithinAt_const (0:X) p P.slab)
  have he := DFunLike.congr_fun (h.fderivWithin (P.unique p hp)) U
  refine he.trans (Prod.ext ?_ rfl)
  change (-(P.n p ^ 2)⁻¹ • fderivWithin ℝ P.n P.slab p) U = _
  rw [_root_.smul_apply,smul_eq_mul,inv_pow]
  rfl

omit hp in
theorem T_slab : Slab.Smooth J.carrier P.T := fun z hz =>
  (P.smooth_n z hz).postcomp (a := fun r : ℝ => ((r⁻¹,0) : Event)) hz isOpen_ne
    (P.n_pos hz).ne' ((contDiffOn_id.inv fun _ h => h).prodMk contDiffOn_const)

/-- The derivative of T paired with a spatial vector. -/
theorem shape_pair (U : Event) (v : X) : P.metric p (P.cov P.T p U) (0,v) =
    (1/2:ℝ) * (P.n p)⁻¹ * P.dh p (1,0) U.2 v + P.dn p (0,v) * U.1 := by
  have hn := (P.n_pos hp).ne'
  have hT : P.dh p (P.T p) = (P.n p)⁻¹ • P.dh p (1,0) := by
    rw [← map_smul]
    congr 1
    simp [T]
  rw [P.cov_apply,map_add,_root_.add_apply,P.T_deriv hp,P.Γ_apply hp,P.metric_apply,hT]
  simp only [T,map_zero,_root_.zero_apply,_root_.smul_apply,smul_eq_mul]
  field_simp
  ring

/-- The derivative of a spatial field along T. -/
theorem field_pair {V : Event → X} (hV : Slab.Smooth J.carrier V) (w : Event) :
    P.metric p (P.cov (fun q => (0,V q)) p (P.T p)) w =
      (P.n p)⁻¹ * P.h p (fderivWithin ℝ V P.slab p (1,0)) w.2 +
        (1/2:ℝ) * (P.n p)⁻¹ * P.dh p (1,0) (V p) w.2 - P.dn p (0,V p) * w.1 := by
  have hn := (P.n_pos hp).ne'
  have hT {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : Event →L[ℝ] G) :
      L (P.T p) = (P.n p)⁻¹ • L (1,0) := by
    rw [← map_smul]
    congr 1
    simp [T]
  have hd : fderivWithin ℝ (fun q => ((0:ℝ),V q)) P.slab p (P.T p) =
      (0,fderivWithin ℝ V P.slab p (P.T p)) := by
    have h := (hasFDerivWithinAt_const (0:ℝ) p P.slab).prodMk
      (slab_differentiable hV hp).hasFDerivWithinAt
    exact DFunLike.congr_fun (h.fderivWithin (P.unique p hp)) (P.T p)
  rw [P.cov_apply,map_add,_root_.add_apply,hd,P.Γ_apply hp,P.metric_apply,hT (P.dh p),hT
    (fderivWithin ℝ V P.slab p)]
  simp only [T,map_zero,map_smul,_root_.zero_apply,_root_.smul_apply,smul_eq_mul]
  field_simp
  ring

end Curvature.SlabMetric
