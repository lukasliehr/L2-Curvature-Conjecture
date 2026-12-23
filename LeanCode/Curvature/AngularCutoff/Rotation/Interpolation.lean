import Curvature.Initial.Cap.Outer.Calculus
import Curvature.Optical.PhaseSlab.AngularObjects

/-!
# Interpolation on the sphere

Lemma `st:angular:sphere-interpolation`. Along a unit great circle the second
derivative of a function is the diagonal of its round Hessian, since the
acceleration is normal to the sphere. The remainder of the first order
expansion at the starting point is therefore at most `ρ² M / 2`. The function
is only `C²`, so the operator form of the Hessian is first identified with
the covariant Hessian at this regularity.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.AngularCutoff.Rotation

open Angular (Sphere Space planeAt identifyPlane tangentIncl greatCircle greatCircle_hasDerivAt)
open Initial (AngularChain.d AngularChain.H AngularChain.restrict AngularChain.projected)
open Initial.Coercivity (radial radial_smooth radial_unit symbol symbol_apply)
open Initial.CapArea (project)
open Initial.Cap.Outer (radial_zero)
open Dispersive (angularD angularD_apply)
open Optical.PhaseSlab (roundH roundH_apply)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Sphere → F} {w : Sphere}

section Regularity

theorem two_le_smooth : (2 : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2

theorem radial_extension {n : WithTop ℕ∞} (hn : n ≤ ∞) (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) n f w) :
    ContDiffAt ℝ n (f ∘ radial) w.val := by
  have he : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) n f (radial w.val) := by rwa [radial_unit]
  exact (he.comp _ ((radial_smooth w).of_le hn)).contDiffAt

/-- The differential on the tangent plane through the radial extension. -/
theorem differential_eq (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) 1 f w) (v : planeAt w) :
    angularD f w v = fderiv ℝ (f ∘ radial) w.val v.val := by
  obtain ⟨u,rfl⟩ := (identifyPlane w).surjective v
  have he := AngularChain.restrict
    ((radial_extension (by simp) hf).differentiableAt one_ne_zero) u
  rw [show (f ∘ radial) ∘ (Subtype.val : Sphere → Space) = f by
    funext y; simp only [Function.comp_apply,radial_unit]] at he
  rw [angularD_apply]
  exact he.symm

/-- For a `C²` function the Hessian is `(∇df)(u,Y) = u(df(Y)) - df(∇_u Y)` with the round
Levi-Civita connection. -/
theorem hessian_intrinsic (hf : ContMDiff (𝓡 2) 𝓘(ℝ,F) 2 f)
    {Y : TangentField Angular.ChartPlane Sphere}
    (hY : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞ (T% Y) w) (u : TangentSpace (𝓡 2) w) :
    roundH f w (identifyPlane w u) (identifyPlane w (Y w)) =
      (show F from mfderiv (𝓡 2) 𝓘(ℝ,F)
        (fun q => angularD f q (identifyPlane q (Y q))) w u) -
      angularD f w (identifyPlane w
        (Coarea.Polar.round_riemannian.toSmoothMetric.vectorDerivative Y w u)) := by
  let Z := Initial.RoundConnection.cartesian Y
  have hZ : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) ∞ Z w := Initial.RoundConnection.cartesian_smooth hY
  have ht : ∀ᶠ q in 𝓝 w, ⟪q.val,Z q⟫ = 0 :=
    .of_forall (Initial.RoundConnection.cartesian_tangent Y)
  have h1 (q : Sphere) : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) 1 f q := (hf q).of_le (by norm_num)
  have hd (q : Sphere) (v : planeAt q) := differential_eq (h1 q) v
  have h₁ := ((radial_extension two_le_smooth (hf w)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero
  have h₂ := (radial_extension le_rfl hZ).differentiableAt (by simp)
  have hc := h₁.hasFDerivAt.clm_apply h₂.hasFDerivAt
  have hh := AngularChain.restrict hc.differentiableAt u
  rw [show (fun x => fderiv ℝ (f ∘ radial) x ((Z ∘ radial) x)) ∘ (Subtype.val : Sphere → Space) =
    (fun q : Sphere => fderiv ℝ (f ∘ radial) q.val (Z q)) by
      funext q; simp only [Function.comp_apply,radial_unit]] at hh
  have key : roundH f w (identifyPlane w u) (identifyPlane w (Y w)) =
      fderiv ℝ (fun x => fderiv ℝ (f ∘ radial) x ((Z ∘ radial) x)) w.val (tangentIncl w u) -
        angularD f w (project w (mfderiv (𝓡 2) 𝓘(ℝ,Space) Z w u)) := by
    rw [hd,hc.fderiv,AngularChain.projected hZ ht,roundH_apply]
    simp only [AngularChain.d,AngularChain.H,Angular.identifyPlane_coe,
      ContinuousLinearMap.comp_apply,add_apply,ContinuousLinearMap.flip_apply,Function.comp_apply,
      radial_unit,map_add]
    abel
  rw [Initial.RoundConnection.projected (hY.mdifferentiableAt (by simp)),
    show (fun q => angularD f q (identifyPlane q (Y q))) =
      fun q : Sphere => fderiv ℝ (f ∘ radial) q.val (Z q) from funext fun q => hd q _]
  exact key.trans (congrArg₂ (· - ·) hh rfl)

end Regularity

section Taylor

/-- Second order remainder with a bound on the second derivative. -/
theorem remainder_bound {g g' g'' : ℝ → F} {M ρ : ℝ} (hρ : 0 ≤ ρ)
    (h₁ : ∀ r, HasDerivAt g (g' r) r) (h₂ : ∀ r, HasDerivAt g' (g'' r) r)
    (hM : ∀ r, ‖g'' r‖ ≤ M) : ‖g ρ - g 0 - ρ • g' 0‖ ≤ ρ ^ 2 * M / 2 := by
  have hd (r : ℝ) (hr : r ∈ Icc 0 ρ) : ‖g' r - g' 0‖ ≤ M * r := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun r => g' r - g' 0)
      (f' := g'') (B := fun r => M * r) (B' := fun _ => M)
      (fun r _ => ((h₂ r).sub_const _).continuousAt.continuousWithinAt)
      (fun r _ => ((h₂ r).sub_const _).hasDerivWithinAt) (by simp) (by fun_prop)
      (fun r _ => by simpa using ((hasDerivAt_id r).const_mul M).hasDerivWithinAt)
      (fun r _ => hM r) hr
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun r => g r - g 0 - r • g' 0) (f' := fun r => g' r - g' 0)
    (a := 0) (b := ρ) (B := fun r => r ^ 2 * M / 2) (B' := fun r => M * r)
    (fun r _ => (((h₁ r).sub_const _).sub ((hasDerivAt_id r).smul_const (g' 0))
      ).continuousAt.continuousWithinAt)
    (fun r _ => ((((h₁ r).sub_const (g 0)).sub ((hasDerivAt_id r).smul_const (g' 0))).congr_deriv
      (by rw [one_smul])).hasDerivWithinAt)
    (by simp) (by fun_prop)
    (fun r _ => by
      have hq := (((hasDerivAt_id r).pow 2).mul_const M).div_const 2
      refine (hq.congr_deriv ?_).hasDerivWithinAt
      simp only [id,Nat.cast_ofNat]
      ring)
    (fun r hr => hd r (Ico_subset_Icc_self hr))
  exact h ⟨hρ,le_rfl⟩

end Taylor

/-- The derivative of the first derivative along a curve. -/
theorem curve_second {G : Space → F} {c c' : ℝ → Space} {c'' : Space} {r : ℝ}
    (hG : ContDiffAt ℝ 2 G (c r)) (h₁ : HasDerivAt c (c' r) r) (h₂ : HasDerivAt c' c'' r) :
    HasDerivAt (fun t => fderiv ℝ G (c t) (c' t))
      (fderiv ℝ (fderiv ℝ G) (c r) (c' r) (c' r) + fderiv ℝ G (c r) c'') r :=
  (((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    |>.comp_hasDerivAt r h₁).clm_apply h₂

section Circle

variable {e : Space} (he : ‖e‖ = 1) (ho : ⟪w.val,e⟫ = 0)

/-- The velocity of the great circle. -/
def velocity (w : Sphere) (e : Space) (r : ℝ) : Space := -Real.sin r • w.val + Real.cos r • e

include he ho

theorem velocity_mem (r : ℝ) : velocity w e r ∈ planeAt (greatCircle w e he ho r) := by
  have hw : ⟪w.val,w.val⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
  have h' : ⟪e,e⟫ = 1 := by rw [real_inner_self_eq_norm_sq,he,one_pow]
  rw [Angular.planeAt_eq]
  refine (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).mpr ?_
  change ⟪Real.cos r • w.val + Real.sin r • e,-Real.sin r • w.val + Real.cos r • e⟫ = 0
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hw,h',ho,
    real_inner_comm w.val e]
  ring

theorem velocity_norm (r : ℝ) : ‖velocity w e r‖ = 1 := by
  have h := Angular.greatCircle_speed w e he ho r
  rwa [(greatCircle_hasDerivAt w e he ho r).deriv] at h

theorem velocity_deriv (r : ℝ) :
    HasDerivAt (velocity w e) (-(greatCircle w e he ho r).val) r := by
  have h := ((Real.hasDerivAt_sin r).neg.smul_const w.val).add
    ((Real.hasDerivAt_cos r).smul_const e)
  refine h.congr_deriv ?_
  change _ = -(Real.cos r • w.val + Real.sin r • e)
  module

/-- The first two derivatives of a `C²` function along a great circle. -/
theorem circle_derivatives (hf : ContMDiff (𝓡 2) 𝓘(ℝ,F) 2 f) (r : ℝ) :
    HasDerivAt (fun r => f (greatCircle w e he ho r))
      (fderiv ℝ (f ∘ radial) (greatCircle w e he ho r).val (velocity w e r)) r ∧
    HasDerivAt (fun r => fderiv ℝ (f ∘ radial) (greatCircle w e he ho r).val (velocity w e r))
      (roundH f (greatCircle w e he ho r) ⟨_,velocity_mem he ho r⟩ ⟨_,velocity_mem he ho r⟩)
      r := by
  have hc : HasDerivAt (fun r => (greatCircle w e he ho r).val) (velocity w e r) r :=
    greatCircle_hasDerivAt w e he ho r
  have hx := radial_extension (w := greatCircle w e he ho r) two_le_smooth (hf _)
  have hd := hx.differentiableAt two_ne_zero
  constructor
  · refine (hd.hasFDerivAt.comp_hasDerivAt r hc).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp only [Function.comp_apply,radial_unit]
  · refine (curve_second hx hc (velocity_deriv he ho r)).congr_deriv ?_
    rw [roundH_apply,AngularChain.H,symbol_apply,map_smul,map_neg,radial_zero hd,smul_zero,
      sub_zero,neg_zero,add_zero]

end Circle

/-- A bound on the function and on the diagonal of its round Hessian bounds its differential,
for every radius `ρ > 0`. -/
theorem sphere_interpolation {a M : ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,F) 2 f) (hs : ∀ q, ‖f q‖ ≤ a)
    (hM : ∀ (q : Sphere) (v : planeAt q), ‖roundH f q v v‖ ≤ M * ‖v‖ ^ 2) {ρ : ℝ} (hρ : 0 < ρ)
    (w : Sphere) (v : planeAt w) :
    ‖angularD f w v‖ ≤ (2 * a / ρ + ρ * M / 2) * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : planeAt w := ‖v‖⁻¹ • v
  have he : ‖(e : Space)‖ = 1 := by
    change ‖e‖ = 1
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn.ne']
  have ho : ⟪w.val,(e : Space)⟫ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).mp (Angular.planeAt_eq w ▸ e.2)
  have h := remainder_bound hρ.le (fun r => (circle_derivatives he ho hf r).1)
    (fun r => (circle_derivatives he ho hf r).2) (M := M) (fun r => by
      refine (hM _ _).trans_eq ?_
      change M * ‖velocity w e r‖ ^ 2 = M
      rw [velocity_norm he ho,one_pow,mul_one])
  have h₀ : greatCircle w e he ho 0 = w := Subtype.ext (by
    change Real.cos 0 • w.val + Real.sin 0 • (e : Space) = w.val
    rw [Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero])
  have hv₀ : velocity w e 0 = e := by
    rw [velocity,Real.sin_zero,Real.cos_zero,neg_zero,zero_smul,one_smul,zero_add]
  rw [h₀,hv₀,← differential_eq ((hf w).of_le (by norm_num))] at h
  have hb : ρ * ‖angularD f w e‖ ≤ 2 * a + ρ ^ 2 * M / 2 := by
    have h1 := norm_sub_norm_le (ρ • angularD f w e) (f (greatCircle w e he ho ρ) - f w)
    rw [norm_smul,Real.norm_of_nonneg hρ.le,
      norm_sub_rev (ρ • angularD f w e)] at h1
    have h2 := (norm_sub_le (f (greatCircle w e he ho ρ)) (f w)).trans (add_le_add (hs _) (hs _))
    linarith
  have hc : ‖angularD f w v‖ = ‖v‖ * ‖angularD f w e‖ := by
    rw [show e = ‖v‖⁻¹ • v from rfl,map_smul,norm_smul,norm_inv,norm_norm,← mul_assoc,
      mul_inv_cancel₀ hn.ne',one_mul]
  rw [hc,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hn.le
  rw [show 2 * a / ρ + ρ * M / 2 = (2 * a + ρ ^ 2 * M / 2) / ρ by field_simp,le_div_iff₀ hρ,
    mul_comm]
  exact hb

end Curvature.AngularCutoff.Rotation
