import Curvature.Optical.NormalRays.Momentum.Regular
import Curvature.Optical.NormalizedPhase.Basic

/-!
# The null frame of a normalized phase

Pointwise consequences of Definition `st:fd119-1:phase`. The spacetime differential of U at
a fixed angle is `b⁻¹g(L,·)`, which contains both the equation `TU = -|∇U|` and the
definition of V. The screen norms are the square sums over orthonormal screen pairs.
-/

open Filter Set
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator
open scoped RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space planeAt)
open NormalData (Event Family Model)
open Dispersive (angularD)
open Chart (Form Lin)

variable {τ m : ℝ} {I : Set ℝ}

namespace Product

variable (P : Product τ m I) (U : Family) (p : Event) (θ : Sphere)

/-- The spacetime differential of the phase at a fixed angle. -/
def dU : Event →L[ℝ] ℝ := fderivWithin ℝ (fun q : Event => U (q.1,q.2,θ)) P.slab p

theorem proj_apply (X : Space) :
    P.proj U p θ X = X - P.h p (P.V U p θ) X • P.V U p θ := rfl

theorem mem_screen (X : Space) : X ∈ P.screen U p θ ↔ P.h p (P.V U p θ) X = 0 := Iff.rfl

theorem gamma_apply (X Y : P.screen U p θ) : P.gamma U p θ X Y = P.h p X.val Y.val := rfl

theorem L_eq : P.L U p θ = ((P.n p)⁻¹,P.V U p θ) := by simp [L,T]

theorem B_eq : P.B U p θ = ((P.n p)⁻¹,-P.V U p θ) := by simp [B,T]

theorem kappa_apply (X : Space) :
    P.kappa U p θ X = P.k p (P.V U p θ) (P.proj U p θ X) := rfl

theorem kappaBar_apply (X : Space) :
    P.kappaBar U p θ X = P.kappa U p θ X - P.h p (P.a p) (P.proj U p θ X) := rfl

theorem chi_apply (X Y : Space) : P.chi U p θ X Y =
    P.second (fun q => P.L U q θ) p (P.proj U p θ X) (P.proj U p θ Y) :=
  ContinuousLinearMap.bilinearComp_apply _ _ _ _ _

theorem dlogb_apply (X : Space) : P.dlogb U p θ X =
    fderivWithin ℝ (fun q => Real.log (P.b U q θ)) P.slab p (0,P.proj U p θ X) := rfl

theorem zeta_apply (X : Space) :
    P.zeta U p θ X = P.kappa U p θ X + P.dlogb U p θ X := rfl

variable {P U p θ}

theorem proj_screen {X : Space} (hX : X ∈ P.screen U p θ) : P.proj U p θ X = X := by
  rw [proj_apply,(mem_screen P U p θ X).mp hX,zero_smul,sub_zero]

/-- On the screen the coefficient forms have the formulas of the definition. -/
theorem coefficients {X Y : Space} (hX : X ∈ P.screen U p θ) (hY : Y ∈ P.screen U p θ) :
    P.kappa U p θ X = P.k p (P.V U p θ) X ∧
    P.kappaBar U p θ X = P.kappa U p θ X - P.h p (P.a p) X ∧
    P.chi U p θ X Y = P.metric p (P.cov (fun q => P.L U q θ) p (0,X)) (0,Y) ∧
    P.dlogb U p θ X = fderivWithin ℝ (fun q => Real.log (P.b U q θ)) P.slab p (0,X) ∧
    P.zeta U p θ X = P.kappa U p θ X + P.dlogb U p θ X := by
  refine ⟨?_,?_,?_,?_,rfl⟩
  · rw [kappa_apply,proj_screen hX]
  · rw [kappaBar_apply,proj_screen hX]
  · rw [chi_apply,proj_screen hX,proj_screen hY,second_apply]
  · rw [dlogb_apply,proj_screen hX]

theorem G_apply (v w : planeAt θ) :
    P.G U p θ v w = P.h p (P.W U p θ v) (P.W U p θ w) := rfl

theorem gramDefect_nonneg : 0 ≤ P.gramDefect U p θ := norm_nonneg _

theorem gramDefect_apply (v w : planeAt θ) :
    |P.G U p θ v w - ⟪v,w⟫| ≤ P.gramDefect U p θ * ‖v‖ * ‖w‖ :=
  (P.G U p θ - (innerSL ℝ : planeAt θ →L[ℝ] planeAt θ →L[ℝ] ℝ)).le_opNorm₂ v w

theorem gramDefect_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v w : planeAt θ, |P.G U p θ v w - ⟪v,w⟫| ≤ c * ‖v‖ * ‖w‖) :
    P.gramDefect U p θ ≤ c :=
  ContinuousLinearMap.opNorm_le_bound₂ _ hc h

end Product

namespace Phase

variable {P : Product τ m I} {U : Family} (h : Phase P U) {p : Event} (hp : p ∈ P.slab) (θ : Sphere)
include h

theorem smooth_at : Slab.Smooth I (fun q : Event => U (q.1,q.2,θ)) :=
  NormalData.fixed_angle h.smooth θ

theorem smooth_on : ContDiffOn ℝ ∞ (fun q : Event => U (q.1,q.2,θ)) P.slab := (h.smooth_at θ).smooth

include hp

theorem has_dU : HasFDerivWithinAt (fun q : Event => U (q.1,q.2,θ)) (P.dU U p θ) P.slab p :=
  ((h.smooth_on θ).differentiableOn (by simp) p hp).hasFDerivWithinAt

theorem grad_pair (v : Space) : P.h p (P.grad U p θ) v = P.dU U p θ (0,v) := by
  rw [Product.grad,P.slope_pair hp,
    (P.slice_deriv ((h.smooth_on θ).differentiableOn (by simp) p hp) hp).fderiv]
  rfl

theorem TU_eq : P.TU U p θ = P.dU U p θ (P.T p) := by
  have ht := P.time_deriv ((h.smooth_on θ).differentiableOn (by simp) p hp)
  have hu : UniqueDiffWithinAt ℝ I p.1 :=
    Time.uniqueDiff P.window.interval P.window.nontrivial p.1 hp.1
  have he : P.T p = (P.n p)⁻¹ • ((1:ℝ),(0:Space)) := by simp [Product.T]
  rw [Product.TU,ht.derivWithin hu,he,map_smul]
  rfl

theorem length_pos : 0 < P.length p (P.grad U p θ) := by
  have hn := h.negative p hp θ
  rw [h.equation p hp θ] at hn
  linarith

theorem b_pos : 0 < P.b U p θ := inv_pos.mpr (h.length_pos hp θ)

omit h hp in
theorem length_eq : P.length p (P.grad U p θ) = (P.b U p θ)⁻¹ := (inv_inv _).symm

theorem TU_b : P.TU U p θ = -(P.b U p θ)⁻¹ := by rw [h.equation p hp θ,length_eq θ]

theorem V_pair (v : Space) : P.h p (P.V U p θ) v = P.b U p θ * P.dU U p θ (0,v) := by
  rw [Product.V,map_smul,smul_apply,smul_eq_mul,h.grad_pair hp]

theorem V_unit : P.h p (P.V U p θ) (P.V U p θ) = 1 := by
  have hl := h.length_pos hp θ
  have hs : P.h p (P.grad U p θ) (P.grad U p θ) = P.length p (P.grad U p θ)^2 :=
    (Real.sq_sqrt (P.h_nonneg hp _)).symm
  rw [Product.V,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,hs,Product.b]
  field_simp

/-- The differential of the phase is a multiple of the null covector. -/
theorem L_pair (X : Event) :
    P.metric p (P.L U p θ) X = P.b U p θ * P.dU U p θ X := by
  have hn := P.n_pos hp
  have hb := h.b_pos hp θ
  have hT : P.dU U p θ (1,0) = -(P.n p * (P.b U p θ)⁻¹) := by
    have he := (h.TU_eq hp θ).symm.trans (h.TU_b hp θ)
    rw [show P.T p = (P.n p)⁻¹ • ((1:ℝ),(0:Space)) by simp [Product.T],map_smul,smul_eq_mul] at he
    field_simp at he ⊢
    linarith
  have hX : X = X.1 • ((1:ℝ),(0:Space)) + (0,X.2) := by ext <;> simp
  have hd : P.dU U p θ X = X.1 * P.dU U p θ (1,0) + P.dU U p θ (0,X.2) := by
    conv_lhs => rw [hX,map_add,map_smul]
    rfl
  rw [P.metric_apply,Product.L_eq,h.V_pair hp,hd,hT]
  field_simp

theorem L_null : P.metric p (P.L U p θ) (P.L U p θ) = 0 := by
  have hn := (P.n_pos hp).ne'
  rw [P.metric_apply,Product.L_eq,h.V_unit hp]
  field_simp
  norm_num

omit h in
theorem L_T : P.metric p (P.L U p θ) (P.T p) = -1 := by
  have hn := (P.n_pos hp).ne'
  rw [P.metric_symm hp,P.T_pair hp,Product.L_eq]
  field_simp

/-- The phase is constant along the generator. -/
theorem dU_L : P.dU U p θ (P.L U p θ) = 0 := by
  have hb := (h.b_pos hp θ).ne'
  have he := h.L_pair hp θ (P.L U p θ)
  rw [h.L_null hp] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hb

theorem V_mem (X : Space) : P.proj U p θ X ∈ P.screen U p θ := by
  rw [Product.mem_screen,Product.proj_apply,map_sub,map_smul,h.V_unit hp]
  simp

theorem proj_V : P.proj U p θ (P.V U p θ) = 0 := by
  rw [Product.proj_apply,h.V_unit hp,one_smul,sub_self]

theorem kappa_V : P.kappa U p θ (P.V U p θ) = 0 := by
  rw [Product.kappa_apply,h.proj_V hp,map_zero]

theorem kappaBar_V : P.kappaBar U p θ (P.V U p θ) = 0 := by
  rw [Product.kappaBar_apply,h.kappa_V hp,h.proj_V hp,map_zero,sub_zero]

theorem zeta_V : P.zeta U p θ (P.V U p θ) = 0 := by
  rw [Product.zeta_apply,Product.dlogb_apply,h.kappa_V hp,h.proj_V hp,zero_add]
  exact map_zero _

theorem chi_V_left (X : Space) : P.chi U p θ (P.V U p θ) X = 0 := by
  rw [Product.chi_apply,h.proj_V hp,map_zero,zero_apply]

theorem chi_V_right (X : Space) : P.chi U p θ X (P.V U p θ) = 0 := by
  rw [Product.chi_apply,h.proj_V hp,map_zero]

/-- The norms of the definition in an arbitrary orthonormal pair of the screen. -/
theorem screen_norms {e : Fin 2 → Space} (h0 : ∀ i, e i ∈ P.screen U p θ)
    (he : ∀ i j, P.h p (e i) (e j) = if i = j then 1 else 0) :
    P.chiNorm U p θ^2 = ∑ i, ∑ j, P.chi U p θ (e i) (e j)^2 ∧
    P.dualNorm p θ (P.kappa U)^2 = ∑ i, P.kappa U p θ (e i)^2 ∧
    P.dualNorm p θ (P.kappaBar U)^2 = ∑ i, P.kappaBar U p θ (e i)^2 ∧
    P.dualNorm p θ (P.zeta U)^2 = ∑ i, P.zeta U p θ (e i)^2 := by
  have hi := P.h_invertible hp
  have hs := P.h_symm hp
  have hd : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  have hV := h.V_unit hp θ
  exact ⟨formNorm_screen hi hs hd hV h0 he (h.chi_V_left hp θ) (h.chi_V_right hp θ),
    covectorNorm_screen hi hs hd hV h0 he (h.kappa_V hp θ),
    covectorNorm_screen hi hs hd hV h0 he (h.kappaBar_V hp θ),
    covectorNorm_screen hi hs hd hV h0 he (h.zeta_V hp θ)⟩

end Phase

end Curvature.Optical.NormalizedPhase
