import Curvature.Optical.Alignment.Face

/-!
# Global graph labels

Item 1 of Definition `st:fd115-3:data` states that every initial section is a graph over `ω^⊥`. The
labels `(v,y)` are then a global diffeomorphism, as the records require. The height ω is transversal
to the levels. Otherwise the derivative of `v = c` along the graph would give `dv = 0`.
-/

open Module Set Manifold IsManifold
open scoped ContDiff Manifold RealInnerProductSpace Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open Optical.NormalizedPhase (AngularBasis)
open Strategy.Provisional (FaceLabels planeCoordinates)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {θ : Sphere} (a : AngularBasis θ)

/-- The projection to `ω^⊥` as a linear map. -/
def planeMap : Space →L[ℝ] R₂ :=
  a.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp (planeAt θ).orthogonalProjectionOnto

theorem planeMap_apply (x : Space) : planeMap a x = planeCoordinates a x :=
  (Strategy.Provisional.planeCoordinates_eq a x).symm

/-- The point over y of height s. -/
def lift (s : ℝ) (y : R₂) : Space := (a.repr.symm y).val + s • θ.val

theorem lift_plane (s : ℝ) (y : R₂) : planeCoordinates a (lift a s y) = y := by
  refine PiLp.ext fun i => ?_
  change ⟪(a i : Space),(a.repr.symm y).val + s • θ.val⟫ = y i
  rw [inner_add_right,inner_smul_right,Strategy.Provisional.adaptedAxes_normal,mul_zero,add_zero]
  change ⟪a i,a.repr.symm y⟫ = y i
  rw [← a.repr_apply_apply,LinearIsometryEquiv.apply_symm_apply]

theorem lift_height (s : ℝ) (y : R₂) : ⟪θ.val,lift a s y⟫ = s := by
  have h₁ (z : Space) (hz : z ∈ planeAt θ) : ⟪θ.val,z⟫ = 0 := by
    rwa [Angular.planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right] at hz
  rw [lift,inner_add_right,h₁ _ (a.repr.symm y).property,inner_smul_right,
    real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
  ring

theorem lift_self (x : Space) : lift a ⟪θ.val,x⟫ (planeCoordinates a x) = x :=
  (plane_split a x).symm

/-- If v has no critical points and each of its levels is a differentiable graph over `ω^⊥`, then
`x ↦ (v(x),proj_{ω^⊥}x)` is a global diffeomorphism. -/
theorem exists_graph_labels {v : Space → ℝ} (hv : ContDiff ℝ ∞ v) (hr : ∀ x, fderiv ℝ v x ≠ 0)
    {h : ℝ → R₂ → ℝ} (hd : ∀ c, Differentiable ℝ (h c))
    (hl : ∀ c x, v x = c ↔ ⟪θ.val,x⟫ = h c (planeCoordinates a x)) :
    ∃ X : FaceLabels ≃ₘ[ℝ] Space, ∀ x, X.symm x = (v x,planeCoordinates a x) := by
  let G : Space → FaceLabels := fun x => (v x,planeMap a x)
  have hG : ContDiff ℝ ∞ G := hv.prodMk (planeMap a).contDiff
  have hb : Function.Bijective G := by
    refine ⟨fun x y hxy => ?_,fun q => ⟨lift a (h q.1 q.2) q.2,?_⟩⟩
    · have h₁ : v x = v y := congrArg Prod.fst hxy
      have h₂ : planeCoordinates a x = planeCoordinates a y := by
        rw [← planeMap_apply,← planeMap_apply]
        exact congrArg Prod.snd hxy
      rw [← lift_self a x,← lift_self a y,(hl (v y) x).mp h₁,(hl (v y) y).mp rfl,h₂]
    · refine Prod.ext ((hl _ _).mpr ?_) ?_
      · rw [lift_height,lift_plane]
      · exact (planeMap_apply a _).trans (lift_plane a _ _)
  have hi (x : Space) : Function.Injective (fderiv ℝ G x) := by
    have hvx := hv.differentiable (by simp) x
    have hG' : fderiv ℝ G x = (fderiv ℝ v x).prod (planeMap a) :=
      (hvx.hasFDerivAt.prodMk (planeMap a).hasFDerivAt).fderiv
    refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
    rw [hG'] at hw
    have h₁ : fderiv ℝ v x w = 0 := congrArg Prod.fst hw
    have h₂ : planeCoordinates a w = 0 := (planeMap_apply a w).symm.trans (congrArg Prod.snd hw)
    have h₃ : w = ⟪θ.val,w⟫ • θ.val := by
      conv_lhs => rw [← lift_self a w,h₂]
      simp [lift]
    by_contra hne
    have hs : ⟪θ.val,w⟫ ≠ 0 := fun h => hne (by rw [h₃,h,zero_smul])
    have h₄ : fderiv ℝ v x θ.val = 0 := by
      rw [h₃,map_smul,smul_eq_mul] at h₁
      exact (mul_eq_zero.mp h₁).resolve_left hs
    refine hr x (ContinuousLinearMap.ext fun z => ?_)
    let c := v x
    let y := planeCoordinates a x
    have hx : lift a (h c y) y = x := by
      rw [← (hl c x).mp rfl]
      exact lift_self a x
    let A : R₂ →L[ℝ] Space :=
      (planeAt θ).subtypeL.comp a.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have h₅ : HasFDerivAt (fun y => lift a (h c y) y) (A + (fderiv ℝ (h c) y).smulRight θ.val) y :=
      A.hasFDerivAt.add ((hd c y).hasFDerivAt.smul_const θ.val)
    have h₆ : HasFDerivAt (fun y => v (lift a (h c y) y))
        ((fderiv ℝ v x).comp (A + (fderiv ℝ (h c) y).smulRight θ.val)) y := by
      have h₇ : HasFDerivAt v (fderiv ℝ v x) (lift a (h c y) y) := by
        rw [hx]
        exact hvx.hasFDerivAt
      exact HasFDerivAt.comp (g := v) (f := fun y => lift a (h c y) y) y h₇ h₅
    have h₈ : (fun y => v (lift a (h c y) y)) = fun _ => c := funext fun y =>
      (hl c _).mpr (by rw [lift_height,lift_plane])
    rw [h₈] at h₆
    have h₉ (q : R₂) : fderiv ℝ v x (a.repr.symm q).val = 0 := by
      have he := DFunLike.congr_fun (h₆.unique (hasFDerivAt_const c y)) q
      change fderiv ℝ v x ((a.repr.symm q).val + fderiv ℝ (h c) y q • θ.val) = 0 at he
      rwa [map_add,map_smul,h₄,smul_zero,add_zero] at he
    rw [← lift_self a z,lift,map_add,map_smul,h₄,h₉,smul_zero,add_zero]
    rfl
  have hs (x : Space) : Function.Surjective (fderiv ℝ G x) := by
    have h₁ : finrank ℝ Space = finrank ℝ FaceLabels := by
      rw [show finrank ℝ FaceLabels = finrank ℝ ℝ + finrank ℝ R₂ from finrank_prod]
      simp
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ G x).toLinearMap) h₁).mp (hi x)
  have hL : IsLocalDiffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,FaceLabels) ∞ G := fun x =>
    chart_inverse (by simp) hG.contMDiff (by
      rw [mfderiv_eq_fderiv]
      exact ⟨hi x,hs x⟩)
  exact ⟨(hL.diffeomorphOfBijective hb).symm,fun x => Prod.ext rfl (planeMap_apply a x)⟩

end Curvature.Optical.Alignment
