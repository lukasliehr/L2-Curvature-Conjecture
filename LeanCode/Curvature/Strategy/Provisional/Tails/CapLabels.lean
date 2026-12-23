import Curvature.Initial.SeedChart.Flat
import Curvature.Strategy.Provisional.CapCharts
import Curvature.Strategy.Provisional.CapProjections
import Curvature.Strategy.Provisional.Exterior
import Curvature.Strategy.Provisional.Labels

/-!
# The two cap maps of an exterior datum

For `st:a28-optical-prefix:tails`. The seed of the preparation gives `v_σ(0,x,ω) = σa_σ(x,ω)`. So
the angular cap map is `σ` times the signed cap chart and the graph cap map is the cap projection.
Both are diffeomorphisms with uniform differential bounds in the Euclidean product norms. For
`|x| ≥ 3/2` the seed is `x·ω`, both maps are restrictions of linear isometries, and the labels have
the length `|x|`.
-/

open Filter Set Manifold
open scoped ContDiff Manifold RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Strategy.Provisional.Tails

open Angular (Space Sphere planeAt planeAt_eq identifyPlane)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Initial.Inversion (Seed)
open Optical (PhaseSpace angular angular_apply phaseMap)
open Optical.NormalData (Sign signs plus minus Ψ)
open Optical.NormalizedPhase (AngularBasis join join_norm label label_norm)

/-- The square of the length of a vector in terms of its component along `ω` and its projection. -/
theorem split_norm (θ : Sphere) (x : Space) :
    ⟪x,θ.val⟫^2 + ‖(planeAt θ).orthogonalProjectionOnto x‖^2 = ‖x‖^2 := by
  have h := (splitting (norm_eq_of_mem_sphere θ) (planeAt_eq θ)).norm_map x
  rw [splitting_apply] at h
  rw [← h,WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
  change _ = (-⟪θ.val,x⟫)^2 + _
  rw [neg_sq,real_inner_comm]
  rfl

section Charts
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Labels with the norm of the target turn a chart with bounded differentials into a chart in the
planar labels with the same bounds. -/
theorem label_chart_bounds (E : FaceLabels ≃L[ℝ] F) (hE : ∀ q, ‖E q‖ = ‖join q‖)
    (Φ : Space ≃ₘ[ℝ] F) {C : ℝ} (h₁ : ∀ x, ‖fderiv ℝ Φ x‖ ≤ C) (h₂ : ∀ q, ‖fderiv ℝ Φ.symm q‖ ≤ C) :
    (∀ q w, ‖fderiv ℝ (E.toDiffeomorph.trans Φ.symm) q w‖ ≤ C * ‖join w‖) ∧
      ∀ x v, ‖join (fderiv ℝ (E.toDiffeomorph.trans Φ.symm).symm x v)‖ ≤ C * ‖v‖ := by
  refine ⟨fun q w => ?_,fun x v => ?_⟩
  · have hc := (Φ.symm.contDiff.differentiable (by simp) (E q)).hasFDerivAt.comp q E.hasFDerivAt
    have he : fderiv ℝ (E.toDiffeomorph.trans Φ.symm) q w = fderiv ℝ Φ.symm (E q) (E w) :=
      DFunLike.congr_fun hc.fderiv w
    rw [he,← hE w]
    exact (fderiv ℝ Φ.symm (E q)).le_of_opNorm_le (h₂ _) _
  · have hc := E.symm.hasFDerivAt.comp x (Φ.contDiff.differentiable (by simp) x).hasFDerivAt
    have he : fderiv ℝ (E.toDiffeomorph.trans Φ.symm).symm x v = E.symm (fderiv ℝ Φ x v) :=
      DFunLike.congr_fun hc.fderiv v
    rw [he,← hE,E.apply_symm_apply]
    exact (fderiv ℝ Φ x).le_of_opNorm_le (h₁ x) v

end Charts

/-! ### The angular labels with a sign -/

section Signed
variable (σ : Sign) {θ : Sphere} (a : AngularBasis θ)

/-- The sign as a unit. It is its own inverse. -/
def unit : ℝˣ := ⟨σ.val,σ.val,TransportedDatum.sign_sq σ,TransportedDatum.sign_sq σ⟩

/-- The angular labels followed by the multiplication with `σ`. -/
def signedLabel : FaceLabels ≃L[ℝ] PhaseSpace θ :=
  (label a).trans (ContinuousLinearEquiv.smulLeft (unit σ))

theorem label_join (q : FaceLabels) : ‖label a q‖ = ‖join q‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((label_norm a q).trans (join_norm q).symm)

theorem signedLabel_norm (q : FaceLabels) : ‖signedLabel σ a q‖ = ‖join q‖ := by
  change ‖σ.val • label a q‖ = _
  rw [norm_smul,Real.norm_eq_abs,TransportedDatum.sign_abs,one_mul,label_join]

theorem signedLabel_symm (w : PhaseSpace θ) :
    (signedLabel σ a).symm w = (label a).symm (σ.val • w) := rfl

/-- The angular differential of `σu`. -/
theorem phaseMap_sign (u : Seed) (x : Space) :
    phaseMap (fun z => σ.val * u z) θ x = σ.val • phaseMap u θ x := by
  have h : angular (fun z => σ.val * u z) θ x = σ.val • angular u θ x := by
    ext v
    obtain ⟨y,rfl⟩ := (identifyPlane θ).surjective v
    rw [smul_apply,angular_apply,angular_apply]
    rcases signs σ with rfl | rfl
    · refine (congrArg (fun f : Sphere → ℝ => mfderiv (𝓡 2) 𝓘(ℝ,ℝ) f θ y)
        (funext fun ν => one_mul (u (x,ν)))).trans (one_smul ℝ _).symm
    · refine (congrArg (fun f : Sphere → ℝ => mfderiv (𝓡 2) 𝓘(ℝ,ℝ) f θ y)
        (funext fun ν => neg_one_mul (u (x,ν)))).trans ?_
      refine (DFunLike.congr_fun (mfderiv_neg (f := fun ν => u (x,ν)) (x := θ)) y).trans ?_
      exact (neg_one_smul ℝ _).symm
  exact congrArg (WithLp.toLp 2) (Prod.ext rfl h)

end Signed

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Preparation p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S : ℝ}
    {T : TransportedDatum S}

/-- The angular cap map is `σ(a_σ,d_ωa_σ)`. -/
theorem cap_phase (hT : CapValues P D hs T) (σ : Sign) (θ : Sphere) (x : Space) :
    Ψ (fun q => T.v σ (q.1,q.2.1) q.2.2) 0 θ x =
      σ.val • phaseMap (signedSeed (P.U D hs) σ) θ x := by
  rw [← phaseMap_sign]
  refine congrArg (fun u : Seed => phaseMap u θ x) (funext fun z => ?_)
  exact (hT.v σ z.1 z.2).trans (signedSeed_value (P.U D hs) σ z.1 z.2).symm

/-- The graph cap map in terms of the seed. -/
theorem cap_graph (hT : CapValues P D hs T) (σ : Sign) {θ : Sphere} (a : AngularBasis θ)
    (x : Space) :
    graphLabels T σ a x = (-P.U D hs (x,seedArgument σ θ),planeCoordinates a x) :=
  Prod.ext (hT.v σ x θ) rfl

/-! ### The affine exterior -/

section Exterior
variable {x : Space} (hx : 3/2 ≤ ‖x‖)
include hx

theorem signedSeed_exterior (P : Preparation p) (D : CutoffInput p)
    (hs : D.d.η.toReal ≤ P.threshold) (σ : Sign) (ν : Sphere) :
    signedSeed (P.U D hs) σ (x,ν) = ⟪x,ν.val⟫ := by
  have h := (P.U_graph D hs).2.2.1 x hx
  rcases signs σ with rfl | rfl
  · rw [signedSeed_plus]
    change -P.U D hs (x,-ν) = _
    rw [h,coe_neg_sphere,inner_neg_right,neg_neg]
  · rw [signedSeed_minus,h]

/-- Outside radius `3/2` the graph labels have the length `|x|`. -/
theorem graph_exterior (hT : CapValues P D hs T) (σ : Sign) {θ : Sphere} (a : AngularBasis θ) :
    ‖join (graphLabels T σ a x)‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [join_norm,cap_graph hT,(P.U_graph D hs).2.2.1 x hx,planeCoordinates_eq,
    LinearIsometryEquiv.norm_map,← split_norm θ x,seedArgument_val,inner_neg_right,neg_neg,
    real_inner_smul_right,mul_pow,sq σ.val,TransportedDatum.sign_sq,one_mul]

/-- Outside radius `3/2` the angular labels have the length `|x|`. -/
theorem angular_exterior (hT : CapValues P D hs T) (σ : Sign) {θ : Sphere} (a : AngularBasis θ) :
    ‖join (angularLabels T σ a (0,x))‖ = ‖x‖ := by
  let K := (planeAt θ).orthogonalProjectionOnto x
  have h₁ : angular (signedSeed (P.U D hs) σ) θ x = InnerProductSpace.toDual ℝ (planeAt θ) K := by
    ext v
    rw [Optical.PreparedInitial.angular_exterior (K := Metric.ball 0 (3/2))
      (fun y hy ν => signedSeed_exterior (by simpa using hy) P D hs σ ν) (by simpa using hx),
      InnerProductSpace.toDual_apply_apply]
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v x).symm
  have h₂ : label a (angularLabels T σ a (0,x)) = σ.val • phaseMap (signedSeed (P.U D hs) σ) θ x :=
    ((label a).apply_symm_apply _).trans (cap_phase hT σ θ x)
  rw [← label_join a,h₂,norm_smul,Real.norm_eq_abs,TransportedDatum.sign_abs,one_mul]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [phaseMap,WithLp.prod_norm_sq_eq_of_L2,h₁,signedSeed_exterior hx]
  change ‖⟪x,θ.val⟫‖^2 + ‖InnerProductSpace.toDual ℝ (planeAt θ) K‖^2 = _
  rw [LinearIsometryEquiv.norm_map,Real.norm_eq_abs,sq_abs,split_norm]

end Exterior

/-! ### The charts -/

/-- For small cap inputs both cap maps of every datum with these cap values are diffeomorphisms, for
all signs, angles and orthonormal bases, with one bound for the differentials and their inverses. -/
theorem exists_cap_labels (P : Preparation p) {ε : ℝ} (hε : 0 < ε) : ∃ ε₁ C₀ : ℝ, ε₁ ∈ Ioc 0 ε ∧
    1 ≤ C₀ ∧ ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold), D.d.η.toReal ≤ ε₁ →
      ∀ {S : ℝ} {T : TransportedDatum S}, CapValues P D hs T →
        ∀ plane round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ,
          ∃ g f : Sign → Sphere → FaceLabels ≃ₘ[ℝ] Space,
            (∀ σ θ x, (g σ θ).symm x = graphLabels T σ (plane σ θ) x) ∧
            (∀ σ θ x, (f σ θ).symm x = angularLabels T σ (round σ θ) (0,x)) ∧
            (∀ σ θ q w, ‖fderiv ℝ (g σ θ) q w‖ ≤ C₀ * ‖join w‖ ∧
              ‖fderiv ℝ (f σ θ) q w‖ ≤ C₀ * ‖join w‖) ∧
            ∀ σ θ x v, ‖join (fderiv ℝ (g σ θ).symm x v)‖ ≤ C₀ * ‖v‖ ∧
              ‖join (fderiv ℝ (f σ θ).symm x v)‖ ≤ C₀ * ‖v‖ := by
  obtain ⟨ag,Dg,ha,hD,hg⟩ := cap_projection_labels P
  obtain ⟨aS,hS,hf⟩ := cap_charts_fields P
  refine ⟨min (min aS ag) ε,max 2 Dg,⟨lt_min (lt_min hS.1 ha.1) hε,min_le_right _ _⟩,
    le_max_of_le_right hD,fun D hs hd S T hT plane round => ?_⟩
  choose g hg₁ hg₂ hg₃ using fun σ θ => hg D hs
    (hd.trans ((min_le_left _ _).trans (min_le_right _ _))) σ θ (plane σ θ)
  choose e he₁ he₂ he₃ using fun σ => (hf D hs
    (hd.trans ((min_le_left _ _).trans (min_le_left _ _))) σ).2.2.2
  have hb (σ θ) := label_chart_bounds (signedLabel σ (round σ θ)) (signedLabel_norm σ (round σ θ))
    (e σ θ) (he₂ σ θ) (he₃ σ θ)
  have h₂ : 2 ≤ max 2 Dg := le_max_left _ _
  have h₃ : Dg ≤ max 2 Dg := le_max_right _ _
  refine ⟨g,fun σ θ => (signedLabel σ (round σ θ)).toDiffeomorph.trans (e σ θ).symm,
    fun σ θ x => (hg₁ σ θ x).trans (cap_graph hT σ (plane σ θ) x).symm,fun σ θ x => ?_,
    fun σ θ q w => ⟨(hg₂ σ θ q w).trans (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)),
      ((hb σ θ).1 q w).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))⟩,
    fun σ θ x v => ⟨(hg₃ σ θ x v).trans (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)),
      ((hb σ θ).2 x v).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))⟩⟩
  change (label (round σ θ)).symm (σ.val • e σ θ x) = (label (round σ θ)).symm _
  rw [he₁ σ θ x]
  exact congrArg (label (round σ θ)).symm (cap_phase hT σ θ x).symm

end Curvature.Strategy.Provisional.Tails
