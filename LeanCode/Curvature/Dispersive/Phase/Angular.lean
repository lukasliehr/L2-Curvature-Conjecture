import Curvature.Initial.AngularChain.Intrinsic
import Curvature.Initial.RoundCaps
import Curvature.Optical.PreparedInitial.Basic

/-!
# Angular derivatives at a fixed point

Definition `st:dispersive:setting` (S2). The differential of a map from the
round sphere to a normed space acts on the Euclidean tangent plane. Its value
on v is the derivative along the normalized line through ω with velocity v.
The covariant Hessian for the constant target connection is
`Initial.AngularChain.H`, see `Initial.AngularChain.intrinsic`.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
namespace Curvature.Dispersive

open Angular (Sphere Space planeAt identifyPlane tangentIncl)
open Initial.Coercivity (radial radial_smooth radial_unit)

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Sphere → F} {θ : Sphere}

/-- The differential on the tangent plane with its Euclidean norm. -/
def angularD (f : Sphere → F) (θ : Sphere) : planeAt θ →L[ℝ] F :=
  LinearMap.toContinuousLinearMap
    ((show TangentSpace (𝓡 2) θ →L[ℝ] F from mfderiv (𝓡 2) 𝓘(ℝ,F) f θ).toLinearMap.comp
      (identifyPlane θ).symm.toLinearMap)

theorem angularD_apply (f : Sphere → F) (θ : Sphere) (v : TangentSpace (𝓡 2) θ) :
    angularD f θ (identifyPlane θ v) = mfderiv (𝓡 2) 𝓘(ℝ,F) f θ v := by
  change mfderiv (𝓡 2) 𝓘(ℝ,F) f θ ((identifyPlane θ).symm (identifyPlane θ v)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- A curve on the sphere through θ with velocity v. -/
def line (θ : Sphere) (v : planeAt θ) (s : ℝ) : Sphere := radial (θ.val + s • v.val)

@[simp] theorem line_zero (θ : Sphere) (v : planeAt θ) : line θ v 0 = θ := by
  rw [line,zero_smul,add_zero,radial_unit]

theorem line_smooth (θ : Sphere) (v : planeAt θ) :
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 2) ∞ (line θ v) 0 := by
  have hc : ContDiff ℝ ∞ (fun s : ℝ => θ.val + s • v.val) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have h := radial_smooth θ
  rw [show θ.val = θ.val + (0:ℝ) • v.val by rw [zero_smul,add_zero]] at h
  exact h.comp (0:ℝ) hc.contMDiff.contMDiffAt

theorem line_continuous (θ : Sphere) (v : planeAt θ) : ContinuousAt (line θ v) 0 :=
  (line_smooth θ v).continuousAt

/-- The angular differential is the derivative along `line`. -/
theorem line_deriv (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ,F) f θ) (v : planeAt θ) :
    HasDerivAt (fun s => f (line θ v s)) (angularD f θ v) 0 := by
  obtain ⟨u,rfl⟩ := (identifyPlane θ).surjective v
  have hf' : MDifferentiableAt (𝓡 2) 𝓘(ℝ,F) f (radial θ.val) := by rwa [radial_unit]
  have hr := (radial_smooth θ).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (f ∘ radial) θ.val := (hf'.comp θ.val hr).differentiableAt
  have he := Initial.AngularChain.restrict hd u
  rw [show (f ∘ radial) ∘ (Subtype.val : Sphere → Space) = f by
    funext y; simp only [Function.comp_apply,radial_unit]] at he
  rw [angularD_apply,← he]
  have hl : HasDerivAt (fun s : ℝ => θ.val + s • tangentIncl θ u) (tangentIncl θ u) 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const (tangentIncl θ u)).const_add θ.val).congr_deriv
      (one_smul ℝ _)
  have hh : HasFDerivAt (f ∘ radial) (fderiv ℝ (f ∘ radial) θ.val)
      (θ.val + (0:ℝ) • tangentIncl θ u) := by
    rw [zero_smul,add_zero]
    exact hd.hasFDerivAt
  exact hh.comp_hasDerivAt (0:ℝ) hl

theorem angularD_of_line (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ,F) f θ) {v : planeAt θ} {y : F}
    (h : HasDerivAt (fun s => f (line θ v s)) y 0) : angularD f θ v = y :=
  (line_deriv hf v).unique h

/-- The angular derivatives of the initial-data modules are the same maps. -/
theorem angularD_eq (hf : ContMDiff (𝓡 2) 𝓘(ℝ,F) 1 f) (θ : Sphere) :
    Initial.RoundCaps.differential f θ = angularD f θ := by
  ext v
  obtain ⟨u,rfl⟩ := (identifyPlane θ).surjective v
  rw [Initial.RoundCaps.differential_eq hf,angularD_apply]

theorem angular_eq (u : Space × Sphere → ℝ) (θ : Sphere) (x : Space) :
    Optical.angular u θ x = angularD (fun ν => u (x,ν)) θ := rfl

/-- Chain rule with a differentiable outer map. -/
theorem angularD_comp {A : F → G} (hA : DifferentiableAt ℝ A (f θ))
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ,F) f θ) (v : planeAt θ) :
    angularD (A ∘ f) θ v = fderiv ℝ A (f θ) (angularD f θ v) := by
  refine angularD_of_line (hA.mdifferentiableAt.comp θ hf) ?_
  have h : HasFDerivAt A (fderiv ℝ A (f θ)) (f (line θ v 0)) := by
    rw [line_zero]
    exact hA.hasFDerivAt
  exact h.comp_hasDerivAt (0:ℝ) (line_deriv hf v)

/-- The round gradient, dual to the angular differential. -/
def angularGradient (f : Sphere → ℝ) (θ : Sphere) : planeAt θ :=
  (InnerProductSpace.toDual ℝ (planeAt θ)).symm (angularD f θ)

theorem angularGradient_pair (f : Sphere → ℝ) (θ : Sphere) (v : planeAt θ) :
    ⟪angularGradient f θ,v⟫ = angularD f θ v := InnerProductSpace.toDual_symm_apply

theorem angularGradient_norm (f : Sphere → ℝ) (θ : Sphere) :
    ‖angularGradient f θ‖ = ‖angularD f θ‖ :=
  (InnerProductSpace.toDual ℝ (planeAt θ)).symm.norm_map _

section Mixed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mixed derivatives in a normed space and one real parameter. -/
theorem mixed_param {K : E × ℝ → F} {z : E} (hK : ContDiffAt ℝ 2 K (z,0)) :
    HasDerivAt (fun s => fderiv ℝ (fun y => K (y,s)) z)
      (fderiv ℝ (fun y => deriv (fun s => K (y,s)) 0) z) 0 := by
  have hd := (hK.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hn : ∀ᶠ w in 𝓝 (z,(0:ℝ)), DifferentiableAt ℝ K w :=
    (hK.eventually (by simp)).mono fun w hw => hw.differentiableAt (by simp)
  have hs : ∀ᶠ s in 𝓝 (0:ℝ), fderiv ℝ (fun y => K (y,s)) z =
      (fderiv ℝ K (z,s)).comp (.inl ℝ E ℝ) := by
    have hc : ContinuousAt (fun s : ℝ => (z,s)) 0 := by fun_prop
    filter_upwards [hc.eventually hn] with s h
    exact (h.hasFDerivAt.comp z (hasFDerivAt_prodMk_left z s)).fderiv
  have hy : ∀ᶠ y in 𝓝 z, deriv (fun s => K (y,s)) 0 = fderiv ℝ K (y,0) (0,1) := by
    have hc : ContinuousAt (fun y : E => (y,(0:ℝ))) z := by fun_prop
    filter_upwards [hc.eventually hn] with y h
    have h' := h.hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const (0:ℝ) y).prodMk (hasDerivAt_id (0:ℝ)))
    exact h'.deriv
  have h₁ : HasDerivAt (fun s : ℝ => (fderiv ℝ K (z,s)).comp (.inl ℝ E ℝ))
      ((fderiv ℝ (fderiv ℝ K) (z,0) (0,1)).comp (.inl ℝ E ℝ)) 0 := by
    have h' := hd.hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const (0:ℝ) z).prodMk (hasDerivAt_id (0:ℝ)))
    exact ((ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip (.inl ℝ E ℝ)).hasFDerivAt.comp_hasDerivAt
      (0:ℝ) h'
  have h₂ : HasFDerivAt (fun y => fderiv ℝ K (y,0) (0,1))
      (((fderiv ℝ (fderiv ℝ K) (z,0)).flip (0,1)).comp (.inl ℝ E ℝ)) z := by
    have h' : HasFDerivAt (fun y => fderiv ℝ K (y,0)) _ z :=
      hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_left z (0:ℝ))
    exact (ContinuousLinearMap.apply ℝ F ((0,1) : E × ℝ)).hasFDerivAt.comp z h'
  rw [Filter.EventuallyEq.fderiv_eq hy,h₂.fderiv]
  refine (h₁.congr_of_eventuallyEq hs).congr_deriv ?_
  ext e
  exact (hK.isSymmSndFDerivAt (by simp)).eq (0,1) (e,0)

/-- The same identity up to the boundary of S. The open representative K
only needs to agree with φ at the permitted points. -/
theorem mixed_within {S : Set E} {φ : E → ℝ → F} {K : E × ℝ → F} {z : E}
    (hK : ContDiffAt ℝ 2 K (z,0)) (hz : z ∈ S) (hS : UniqueDiffWithinAt ℝ S z)
    (he : ∀ᶠ w in 𝓝 (z,(0:ℝ)), w.1 ∈ S → K w = φ w.1 w.2) :
    HasDerivAt (fun s => fderivWithin ℝ (fun y => φ y s) S z)
      (fderivWithin ℝ (fun y => deriv (φ y) 0) S z) 0 := by
  have hn : ∀ᶠ w in 𝓝 (z,(0:ℝ)), ContDiffAt ℝ 2 K w := hK.eventually (by simp)
  have H := he.curry_nhds
  have H' : ∀ᶠ s in 𝓝 (0:ℝ), ∀ᶠ y in 𝓝 z, y ∈ S → K (y,s) = φ y s := by
    rw [nhds_prod_eq] at he
    exact (Filter.eventually_swap_iff.mp he).curry
  have hs : (fun s => fderivWithin ℝ (fun y => φ y s) S z) =ᶠ[𝓝 0]
      fun s => fderiv ℝ (fun y => K (y,s)) z := by
    have hc : ContinuousAt (fun s : ℝ => (z,s)) 0 := by fun_prop
    filter_upwards [H',hc.eventually hn] with s h hd
    have hd' : DifferentiableAt ℝ (fun y => K (y,s)) z :=
      ((hd.differentiableAt (by simp)).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_left z s)).differentiableAt
    have hg : (fun y => φ y s) =ᶠ[𝓝[S] z] fun y => K (y,s) :=
      eventually_nhdsWithin_iff.mpr (h.mono fun y hy hx => (hy hx).symm)
    rw [hg.fderivWithin_eq (hg.eq_of_nhdsWithin hz)]
    exact fderivWithin_eq_fderiv hS hd'
  have hy : (fun y => deriv (φ y) 0) =ᶠ[𝓝[S] z] fun y => deriv (fun s => K (y,s)) 0 := by
    refine eventually_nhdsWithin_iff.mpr (H.mono fun y hy hx => ?_)
    exact Filter.EventuallyEq.deriv_eq (hy.mono fun s h => (h hx).symm)
  have hd : DifferentiableAt ℝ (fun y => deriv (fun s => K (y,s)) 0) z := by
    have hd := (hK.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h' : HasFDerivAt (fun y => fderiv ℝ K (y,0)) _ z :=
      hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_left z (0:ℝ))
    refine ((ContinuousLinearMap.apply ℝ F ((0,1) : E × ℝ)).hasFDerivAt.comp z
      h').differentiableAt.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun y : E => (y,(0:ℝ))) z := by fun_prop
    filter_upwards [hc.eventually hn] with y h
    exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const (0:ℝ) y).prodMk (hasDerivAt_id (0:ℝ)))).deriv
  rw [hy.fderivWithin_eq (hy.eq_of_nhdsWithin hz),fderivWithin_eq_fderiv hS hd]
  exact (mixed_param hK).congr_of_eventuallyEq hs

end Mixed

end Curvature.Dispersive
