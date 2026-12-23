import Curvature.Optical.PhaseSlab.AngularCommute
import Curvature.Optical.PhaseSlab.AngularProducts
import Curvature.Optical.PhaseSlab.AngularSplit
import Curvature.Optical.PhaseSlab.Incoming
import Curvature.Optical.PhaseSlab.Rays

/-!
# Transport of the angular phase values

Lemma `st:geometry-scope:phase-values`. At a fixed point and with `L = L(ω)` fixed, the function
`ν ↦ du_ν(L)` equals `b(ν)⁻¹ ½|N(ν) - N(ω)|²`. It vanishes to second order at ω with round Hessian
`b⁻¹G`. Since the spacetime differential commutes with `d_ω` and `∇^σd_ω`, this gives
`L(d_au) = 0` and `L((∇^σd_ωu)_ab) = b⁻¹G_ab`. Integration along `Ψ` gives the two consequences.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PhaseSlab

open Angular (Sphere Space planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open ClosedData (coords)
open Dispersive (angularD)
open Slab (side coord)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M}

local notation "𝓢" => 𝓘(ℝ,E)

section Pointwise

variable (P : PositivePhase D (EuclideanSpace ℝ (Fin 2)) (univ : Set Sphere))
    {p : ℝ × M} {θ : Sphere} (hp : p.1 ∈ J.carrier)

/-- The function `d_au` on the slab, at a fixed angle and direction. -/
def angularValue (θ : Sphere) (a : planeAt θ) (q : ℝ × M) : ℝ :=
  angularD (fun ν => P.phase ν q) θ a

/-- The function `(∇^σd_ωu)_ab` on the slab. -/
def angularHess (θ : Sphere) (a c : planeAt θ) (q : ℝ × M) : ℝ :=
  roundH (fun ν => P.phase ν q) θ a c

include hp

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem gradU_eq (ν : Sphere) : P.gradU p ν = -((P.b p ν)⁻¹ • normal P p ν) := by
  have hb := (P.b_pos hp (mem_univ ν)).ne'
  rw [normal,smul_neg,neg_neg,smul_smul,inv_mul_cancel₀ hb,one_smul]

/-- `∇(d_au) = -b⁻¹A_a + b⁻²(d_ab)N`. -/
theorem grad_angular (a : planeAt θ) : D.grad p (angularValue P θ a) =
    -((P.b p θ)⁻¹ • normalD P p θ a) +
      ((P.b p θ ^ 2)⁻¹ * angularD (fun ν => P.b p ν) θ a) • normal P p θ := by
  let C : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] E :=
    (D.slice p).inverse.comp ((ContinuousLinearMap.inr ℝ ℝ E).precomp ℝ)
  have h1 : D.grad p (angularValue P θ a) =
      angularD (fun ν => C (diff (E := E) J (P.phase ν) p)) θ a := by
    rw [angularD_clm C (diff_smooth_angle P hp θ),← diff_angularD P hp a]
    exact PositivePhase.grad_diff (smooth_angular P θ a) hp
  have h2 : (fun ν => C (diff (E := E) J (P.phase ν) p)) =
      fun ν => (-ContinuousLinearMap.id ℝ E) ((P.b p ν)⁻¹ • normal P p ν) := funext fun ν =>
    (PositivePhase.grad_diff (smooth_phase P (mem_univ ν)) hp).symm.trans (gradU_eq P hp ν)
  have hb := lapse_smooth P hp (mem_univ θ)
  have hb0 := (P.b_pos hp (mem_univ θ)).ne'
  have hN := normal_smooth P hp (mem_univ θ)
  have hi : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν => (P.b p ν)⁻¹) θ := hb.inv₀ hb0
  have hy : ContMDiffAt (𝓡 2) 𝓢 ∞ (fun ν => (P.b p ν)⁻¹ • normal P p ν) θ := hi.smul hN
  rw [h1,h2,angularD_clm _ hy,angularD_smul (hi.mdifferentiableAt (by simp))
    (hN.mdifferentiableAt (by simp)),angularD_inv (hb.mdifferentiableAt (by simp)) hb0]
  change -((P.b p θ)⁻¹ • normalD P p θ a +
    (-((P.b p θ ^ 2)⁻¹ * angularD (fun ν => P.b p ν) θ a)) • normal P p θ) = _
  rw [neg_add,neg_smul,neg_neg]

/-- `A_a(d_cu) = -b⁻¹G_ac`. -/
theorem normal_angular (a c : planeAt θ) :
    diff J (angularValue P θ c) p ((0:ℝ),normalD P p θ a) =
      -((P.b p θ)⁻¹ * normalG P p θ a c) := by
  have hs : D.slice p (normalD P p θ c) (normalD P p θ a) = normalG P p θ a c := by
    rw [normalG_apply]
    exact (D.riemannian p.1 hp).symm p.2 _ _
  have h0 : D.slice p (normal P p θ) (normalD P p θ a) = 0 :=
    ((D.riemannian p.1 hp).symm p.2 _ _).trans (normalD_normal P hp a)
  have hf : SmoothFunction J E (angularValue P θ c) := smooth_angular P θ c
  rw [diff_slice hf hp D,← D.grad_pair hp (angularValue P θ c)]
  change D.slice p (D.grad p (angularValue P θ c)) (normalD P p θ a) = _
  rw [grad_angular P hp c,map_add,map_neg,map_smul,map_smul,add_apply,neg_apply,smul_apply,
    smul_apply,hs,h0,smul_zero,add_zero,smul_eq_mul]

/-- `du_ν(L(ω)) = b(ν)⁻¹ ½|N(ν) - N(ω)|²`. -/
theorem du_outgoing (ν : Sphere) : diff (E := E) J (P.phase ν) p (P.L p θ) =
    (P.b p ν)⁻¹ * ((1/2:ℝ) * D.slice p (normal P p ν - normal P p θ)
      (normal P p ν - normal P p θ)) := by
  have hn := (D.positive p.1 hp p.2).ne'
  have hL (ν : Sphere) : P.L p ν = ((D.n p)⁻¹,normal P p ν) :=
    Prod.ext (add_zero _) (zero_add _)
  have hs : D.slice p (normal P p θ) (normal P p ν) = D.slice p (normal P p ν) (normal P p θ) :=
    (D.riemannian p.1 hp).symm p.2 _ _
  have hm : D.metric p (P.L p ν) (P.L p θ) =
      -1 + D.slice p (normal P p ν) (normal P p θ) := by
    rw [hL,hL,metric_slice D]
    field_simp
  rw [du_pair P hp (mem_univ ν),hm]
  simp only [map_sub,sub_apply]
  rw [normal_unit P hp (mem_univ ν),normal_unit P hp (mem_univ θ),hs]
  ring

private theorem outgoing_values (a c : planeAt θ) :
    angularD (fun ν => diff (E := E) J (P.phase ν) p (P.L p θ)) θ a = 0 ∧
    roundH (fun ν => diff (E := E) J (P.phase ν) p (P.L p θ)) θ a c =
      (P.b p θ)⁻¹ * normalG P p θ a c := by
  have hb := lapse_smooth P hp (mem_univ θ)
  have hb0 := (P.b_pos hp (mem_univ θ)).ne'
  have hN := normal_smooth P hp (mem_univ θ)
  have hi : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν => (P.b p ν)⁻¹) θ := hb.inv₀ hb0
  have hF : ContMDiffAt (𝓡 2) 𝓢 ∞ (fun ν => normal P p ν - normal P p θ) θ :=
    hN.sub contMDiffAt_const
  have hsy := (D.riemannian p.1 hp).symm p.2
  have hq : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν => D.slice p (normal P p ν - normal P p θ)
      (normal P p ν - normal P p θ)) θ := (quad_smooth.contMDiff.contMDiffAt).comp θ hF
  let H : ℝ →L[ℝ] ℝ := (1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hh : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν => H (D.slice p (normal P p ν - normal P p θ)
      (normal P p ν - normal P p θ))) θ := H.contDiff.contMDiff.contMDiffAt.comp θ hq
  have h1 (w : planeAt θ) : angularD (fun ν => normal P p ν - normal P p θ) θ w =
      normalD P p θ w := angularD_sub_const (hN.mdifferentiableAt (by simp)) _ w
  obtain ⟨hq1,hq2⟩ := angular_quad (g := D.slice p) hsy hF a c
  have hq1' := (angular_quad (g := D.slice p) hsy hF c a).1
  rw [sub_self,map_zero,zero_apply,mul_zero] at hq1 hq1'
  rw [sub_self,map_zero,zero_apply,mul_zero,add_zero,h1,h1] at hq2
  have hd1 : angularD (fun ν => H (D.slice p (normal P p ν - normal P p θ)
      (normal P p ν - normal P p θ))) θ a = 0 := by
    rw [angularD_clm H hq,hq1,map_zero]
  have hd2 : angularD (fun ν => H (D.slice p (normal P p ν - normal P p θ)
      (normal P p ν - normal P p θ))) θ c = 0 := by
    rw [angularD_clm H hq,hq1',map_zero]
  have hd3 : roundH (fun ν => H (D.slice p (normal P p ν - normal P p θ)
      (normal P p ν - normal P p θ))) θ a c = normalG P p θ a c := by
    rw [roundH_clm H hq,hq2]
    change (1/2:ℝ) * (2 * normalG P p θ a c) = _
    ring
  have h0 : H (D.slice p (normal P p θ - normal P p θ) (normal P p θ - normal P p θ)) = 0 := by
    rw [sub_self,map_zero,map_zero]
  have he : (fun ν => diff (E := E) J (P.phase ν) p (P.L p θ)) = fun ν => (P.b p ν)⁻¹ *
      H (D.slice p (normal P p ν - normal P p θ) (normal P p ν - normal P p θ)) :=
    funext fun ν => du_outgoing P hp ν
  obtain ⟨hm1,hm2⟩ := angular_mul hi hh a c
  rw [he,hm1,hm2,hd1,hd2,hd3,h0]
  constructor <;> ring

/-- `L(d_au) = 0`. -/
theorem outgoing_angular (a : planeAt θ) : diff J (angularValue P θ a) p (P.L p θ) = 0 := by
  have h := congrArg (fun A : Lin (ℝ × E) ℝ => A (P.L p θ)) (diff_angularD P hp a)
  refine h.trans ?_
  exact (angularD_clm (ContinuousLinearMap.apply ℝ ℝ (P.L p θ)) (diff_smooth_angle P hp θ)
    a).symm.trans (outgoing_values P hp a a).1

/-- `L((∇^σd_ωu)_ac) = b⁻¹G_ac`. -/
theorem outgoing_hess (a c : planeAt θ) : diff J (angularHess P θ a c) p (P.L p θ) =
    (P.b p θ)⁻¹ * normalG P p θ a c := by
  have h := congrArg (fun A : Lin (ℝ × E) ℝ => A (P.L p θ)) (diff_roundH P hp a c)
  refine h.trans ?_
  exact (roundH_clm (ContinuousLinearMap.apply ℝ ℝ (P.L p θ)) (diff_smooth_angle P hp θ)
    a c).symm.trans (outgoing_values P hp a c).2

end Pointwise

end Curvature.Optical.PhaseSlab
