import Curvature.Strategy.Provisional.AngularCharts
import Curvature.Strategy.Provisional.Tails.CapLabels

/-!
# The slice charts of the signed phases

For `st:fd180-5:labels`. For the phase `u_σ` of a pair the null lapse is `b_σ = |∇u_σ|⁻¹`, the unit
normal is `N_σ = b_σ∇u_σ` and the angular Gram form is `G_σ = g_t(d_ωN_σ,d_ωN_σ)`. In terms of the
positive phase `v_σ = σu_σ` they are `b`, `σV` and the Gram form of V, and the generator is
`Y = T + σN_σ`. The passage from `v_σ` to `u_σ` multiplies the chart `(v_σ,d_ωv_σ)` by σ. So the
angular estimates at r give the diffeomorphism `(u_σ,d_ωu_σ)` onto `ℝ ⊕ T*_ω𝕊²` with the metric
bound `128r`, and the comparison by two for `128r ≤ 1/2`, also in the labels `ℝ × T_ω𝕊²` of the
optical map.
-/

open Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive (angularD angularGradient Target)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.Lapse (Framed)
open Optical.NormalData (Event Seed Sign Ψ)
open Optical.NormalizedPhase (AngularBasis label roundLabel roundLabel_eq roundLabel_self)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S : ℝ}

namespace PhasePair
variable {B : Framed S} (Q : PhasePair B) (σ : Sign)

/-- The null lapse `b_σ = |∇u_σ|_{g_t}⁻¹` of `u_σ`. -/
def nullLapse (z : Event) (θ : Sphere) : ℝ := (B.product.length z (Q.grad σ θ z))⁻¹

/-- The unit normal `N_σ = b_σ∇u_σ` of `u_σ`. -/
def unitNormal (z : Event) (θ : Sphere) : Space := Q.nullLapse σ z θ • Q.grad σ θ z

/-- The angular Gram form `G_σ = g_t(d_ωN_σ,d_ωN_σ)` on the round tangent space. -/
def normalGram (z : Event) (θ : Sphere) : planeAt θ →L[ℝ] planeAt θ →L[ℝ] ℝ :=
  (B.product.slice z).bilinearComp (angularD (Q.unitNormal σ z) θ) (angularD (Q.unitNormal σ z) θ)

/-- The generator of the face is `Y = T + σN_σ`. -/
theorem generator_unit (z : Event) (θ : Sphere) :
    Q.L σ θ z = B.T z + (0,σ.val • Q.unitNormal σ z θ) := by
  refine congrArg (fun w => B.T z + (0,w)) ?_
  change (σ.val / Q.slope σ θ z) • Q.grad σ θ z = σ.val • (Q.slope σ θ z)⁻¹ • Q.grad σ θ z
  rw [smul_smul,div_eq_mul_inv]

section Fields
variable (hS : S ≤ 1) (hv : B.Vacuum) (hm : B.Maximal) {z : Event} (hz : z.1 ∈ Icc 0 S)
include hz

theorem nullLapse_eq (θ : Sphere) :
    Q.nullLapse σ z θ = (Q.transported hS hv hm).b σ z θ := by
  have h₂ : Q.grad σ θ z = σ.val • (Q.transported hS hv hm).raised σ z θ :=
    (Q.transported hS hv hm).grad_u hz
  have h₃ : B.product.length z (σ.val • (Q.transported hS hv hm).raised σ z θ) =
      ((Q.transported hS hv hm).b σ z θ)⁻¹ := by
    refine ((Q.transported hS hv hm).length_smul _ _).trans ?_
    rw [TransportedDatum.sign_abs,one_mul]
    exact ((Q.transported hS hv hm).b_inv hz).symm
  rw [nullLapse,h₂,h₃,inv_inv]

theorem unitNormal_eq (θ : Sphere) :
    Q.unitNormal σ z θ = σ.val • (Q.transported hS hv hm).V σ z θ := by
  have h₂ : Q.grad σ θ z = σ.val • (Q.transported hS hv hm).raised σ z θ :=
    (Q.transported hS hv hm).grad_u hz
  rw [unitNormal,h₂,Q.nullLapse_eq σ hS hv hm hz,smul_comm]
  rfl

theorem normalGram_eq (θ : Sphere) :
    Q.normalGram σ z θ = angularGram (Q.transported hS hv hm) σ z θ := by
  have hV := (normal_angle (Q.transported hS hv hm) σ hz θ).mdifferentiableAt (by simp)
  have hd (ζ : planeAt θ) : angularD (Q.unitNormal σ z) θ ζ =
      σ.val • angularD ((Q.transported hS hv hm).V σ z) θ ζ := by
    have hN : Q.unitNormal σ z = (σ.val • ContinuousLinearMap.id ℝ Space) ∘
        (Q.transported hS hv hm).V σ z := funext fun ν => Q.unitNormal_eq σ hS hv hm hz ν
    rw [hN,Dispersive.angularD_comp (σ.val • ContinuousLinearMap.id ℝ Space).differentiableAt hV,
      ContinuousLinearMap.fderiv]
    rfl
  ext ζ ξ
  change B.product.slice z (angularD (Q.unitNormal σ z) θ ζ) (angularD (Q.unitNormal σ z) θ ξ) =
    B.product.slice z (angularD ((Q.transported hS hv hm).V σ z) θ ζ)
      (angularD ((Q.transported hS hv hm).V σ z) θ ξ)
  rw [hd,hd,map_smul,map_smul,_root_.smul_apply,smul_smul,TransportedDatum.sign_sq,one_smul]

end Fields
end PhasePair

/-! ### Isometries of the label space -/

section Isometry
variable {θ : Sphere} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : PhaseSpace θ ≃L[ℝ] F) (f : Space ≃ₘ[ℝ] PhaseSpace θ)
    {G : Space → Space →L[ℝ] Space →L[ℝ] ℝ} {δ : ℝ}

/-- The inverse of a chart followed by a linear map of the labels, and its differential. -/
theorem isometry_symm (y Y : F) :
    (f.trans E.toDiffeomorph).symm y = f.symm (E.symm y) ∧
      fderiv ℝ (f.trans E.toDiffeomorph).symm y Y = fderiv ℝ f.symm (E.symm y) (E.symm Y) :=
  ⟨rfl,DFunLike.congr_fun ((f.symm.contDiff.differentiable (by simp) (E.symm y)).hasFDerivAt.comp y
    E.symm.hasFDerivAt).fderiv Y⟩

/-- A chart whose pulled-back metric differs from the round metric by at most `δ ≤ 1/2` has
comparison two, also after an isometry of the labels. -/
theorem isometry_comparison (hE : ∀ y, ‖E y‖ = ‖y‖) (hδ : δ ≤ 1/2)
    (H : ∀ y Y Z, |G (f.symm y) (fderiv ℝ f.symm y Y) (fderiv ℝ f.symm y Z) - roundLabel Y Z| ≤
      δ * ‖Y‖ * ‖Z‖) (y Y : F) :
    2⁻¹ * ‖Y‖^2 ≤ G ((f.trans E.toDiffeomorph).symm y) (fderiv ℝ (f.trans E.toDiffeomorph).symm y Y)
        (fderiv ℝ (f.trans E.toDiffeomorph).symm y Y) ∧
      G ((f.trans E.toDiffeomorph).symm y) (fderiv ℝ (f.trans E.toDiffeomorph).symm y Y)
        (fderiv ℝ (f.trans E.toDiffeomorph).symm y Y) ≤ 2 * ‖Y‖^2 := by
  have hn : ‖E.symm Y‖ = ‖Y‖ := by rw [← hE,E.apply_symm_apply]
  have h := H (E.symm y) (E.symm Y) (E.symm Y)
  rw [roundLabel_self,hn,mul_assoc,← sq,abs_le] at h
  have hq := mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖Y‖)
  rw [(isometry_symm E f y Y).1,(isometry_symm E f y Y).2]
  constructor <;> linarith [h.1,h.2,sq_nonneg ‖Y‖]

variable (σ : Sign)

/-- The multiplication with the sign on the label space. -/
def signIsometry : PhaseSpace θ ≃L[ℝ] PhaseSpace θ := ContinuousLinearEquiv.smulLeft (Tails.unit σ)

theorem signIsometry_apply (y : PhaseSpace θ) :
    signIsometry σ y = σ.val • y ∧ (signIsometry σ).symm y = σ.val • y := ⟨rfl,rfl⟩

theorem signIsometry_norm (y : PhaseSpace θ) : ‖signIsometry σ y‖ = ‖y‖ := by
  rw [(signIsometry_apply σ y).1,norm_smul,Real.norm_eq_abs,TransportedDatum.sign_abs,one_mul]

/-- The round metric of the labels is invariant under the sign. -/
theorem roundLabel_sign (Y Z : PhaseSpace θ) :
    roundLabel (σ.val • Y) (σ.val • Z) = roundLabel Y Z := by
  have a : AngularBasis θ :=
    (stdOrthonormalBasis ℝ (planeAt θ)).reindex (finCongr (Angular.planeAt_finrank θ))
  rw [roundLabel_eq a,roundLabel_eq a,map_smul,map_smul,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,TransportedDatum.sign_sq,one_mul]

end Isometry

/-! ### The charts of `u_σ` -/

namespace AngularEstimates
variable {Λ r : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {a : Seed}
    (H : AngularEstimates h a r) (σ : Sign) (θ : Sphere) {t : ℝ} (ht : t ∈ Icc 0 S)
include H ht

/-- The slice chart `(u_σ,d_ωu_σ)` is a diffeomorphism onto `ℝ ⊕ T*_ω𝕊²`. The pulled-back slice
metric differs from the round metric by at most `128r`. -/
theorem signed_chart : ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ, ⇑e = Ψ (T.u σ) t θ ∧
    ∀ y Y Z, |T.slab.slice (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Z) -
      roundLabel Y Z| ≤ 128 * r * ‖Y‖ * ‖Z‖ := by
  obtain ⟨f,hf,hm⟩ := H.metric σ θ t ht
  refine ⟨f.trans (signIsometry σ).toDiffeomorph,funext fun x => ?_,fun y Y Z => ?_⟩
  · have h₁ : f x = σ.val • Ψ (T.u σ) t θ x :=
      (congrFun hf x).trans (Tails.phaseMap_sign σ (NormalData.slice (T.u σ) t) x)
    change σ.val • f x = _
    rw [h₁,smul_smul,TransportedDatum.sign_sq,one_smul]
  · rw [(isometry_symm (signIsometry σ) f y Y).1,(isometry_symm (signIsometry σ) f y Y).2,
      (isometry_symm (signIsometry σ) f y Z).2]
    have he := hm ((signIsometry σ).symm y) ((signIsometry σ).symm Y) ((signIsometry σ).symm Z)
    have hn (W : PhaseSpace θ) : ‖(signIsometry σ).symm W‖ = ‖W‖ := signIsometry_norm σ W
    rwa [hn,hn,(signIsometry_apply σ Y).2,(signIsometry_apply σ Z).2,roundLabel_sign] at he

/-- For `128r ≤ 1/2` this chart has comparison two. -/
theorem signed_comparison (hr : 128 * r ≤ 1/2) : ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ,
    ⇑e = Ψ (T.u σ) t θ ∧
    (∀ y Y, 2⁻¹ * ‖Y‖^2 ≤
        T.slab.slice (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ∧
      T.slab.slice (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ≤ 2 * ‖Y‖^2) ∧
    ∀ y Y Z, |T.slab.slice (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Z) -
      roundLabel Y Z| ≤ 128 * r * ‖Y‖ * ‖Z‖ := by
  obtain ⟨e,he,hm⟩ := H.signed_chart σ θ ht
  exact ⟨e,he,fun y Y => isometry_comparison (G := fun x => T.slab.slice (t,x))
    (ContinuousLinearEquiv.refl ℝ (PhaseSpace θ)) e (fun _ => rfl) hr hm y Y,hm⟩

end AngularEstimates

/-- The chart in the labels `ℝ × T_ω𝕊²` of the optical map on the closed product. The round
gradient replaces the angular differential, which is an isometry. -/
theorem PhasePair.optical_chart {B : Framed S} (Q : PhasePair B) (σ : Sign) (hS : S ≤ 1)
    (hv : B.Vacuum) (hm : B.Maximal) {Λ r : ℝ} {h : UniformDatum (Q.transported hS hv hm) Λ}
    {a : Seed} (H : AngularEstimates h a r) (hr : 128 * r ≤ 1/2) (t : B.times) (θ : Sphere) :
    ∃ e : Space ≃ₘ[ℝ] Target θ,
      ⇑e = opticalMap (P := fun _ => Space) slice (Q.joint σ) t θ ∧
      ∀ y Y : Target θ, 2⁻¹ * ‖Y‖^2 ≤
          B.g (t.val,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ∧
        B.g (t.val,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ≤ 2 * ‖Y‖^2 := by
  have b : AngularBasis θ :=
    (stdOrthonormalBasis ℝ (planeAt θ)).reindex (finCongr (Angular.planeAt_finrank θ))
  obtain ⟨f,hf,hg⟩ := H.metric σ θ t.val t.property
  let E : PhaseSpace θ ≃L[ℝ] Target θ := (label b).symm.trans ((planeLabels b).trans
    (ContinuousLinearEquiv.smulLeft (Tails.unit σ)))
  have hE (y : PhaseSpace θ) : ‖E y‖ = ‖y‖ := by
    change ‖σ.val • planeLabels b ((label b).symm y)‖ = ‖y‖
    rw [norm_smul,Real.norm_eq_abs,TransportedDatum.sign_abs,one_mul,planeLabels_norm,
      ← Tails.label_join b,(label b).apply_symm_apply]
  refine ⟨f.trans E.toDiffeomorph,funext fun x => ?_,
    isometry_comparison (G := fun x => B.g (t.val,x)) E f hE hr hg⟩
  rw [Q.optical_labels σ hS hv hm t b x]
  exact congrArg (fun y => σ.val • planeLabels b ((label b).symm y)) (congrFun hf x)

end Curvature.Strategy.Provisional
