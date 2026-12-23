import Curvature.Analysis.GlobalInverse
import Curvature.Optical.InitialCap.Affine
import Curvature.Optical.InitialCap.Bridge
import Curvature.Strategy.Provisional.CapTransfer

/-!
# The two signed cap projections

Lemma `st:fe152-1:projections`. For a common cap preparation and small size the differential of
`U(·,ν)` differs from the covector `ν` by at most 1/4. Hence `x ↦ x + (U(x,ν) - ⟨x,ν⟩)ν` is a global
diffeomorphism, and the orthogonal splitting `z ↦ (-⟨ν,z⟩,pr_{ν^⊥}z)` turns it into the cap
projection at `ν = -σω`. This includes the size zero, where `U` is affine.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ContDiff ENNReal Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Initial
open Initial.Annulus (CutoffInput Parameters)
open Initial.Inversion (flat)
open Optical
open Optical.NormalData (Sign)
open Optical.NormalizedPhase (AngularBasis join join_norm)

set_option synthInstance.maxSize 3072

/-! ### The orthogonal splitting -/

section Splitting
variable {ν : Space} (hν : ‖ν‖ = 1) {K : Submodule ℝ Space} (hK : K = (ℝ ∙ ν)ᗮ)

/-- The linear map `z ↦ (-⟨ν,z⟩,pr_K z)` with the Euclidean norm on the target. -/
def splittingMap (ν : Space) (K : Submodule ℝ Space) : Space →ₗ[ℝ] WithLp 2 (ℝ × K) :=
  (WithLp.linearEquiv 2 ℝ (ℝ × K)).symm.toLinearMap ∘ₗ
    ((-innerSL ℝ ν).toLinearMap.prod K.orthogonalProjectionOnto.toLinearMap)

theorem splittingMap_apply (z : Space) :
    splittingMap ν K z = WithLp.toLp 2 (-⟪ν,z⟫,K.orthogonalProjectionOnto z) := rfl

include hν hK in
theorem splittingMap_norm (z : Space) : ‖splittingMap ν K z‖ = ‖z‖ := by
  subst hK
  have h₁ : ‖(ℝ ∙ ν).orthogonalProjectionOnto z‖ = ‖⟪ν,z⟫‖ := by
    have h := Submodule.starProjection_unit_singleton ℝ hν z
    rw [Submodule.starProjection_apply] at h
    change ‖((ℝ ∙ ν).orthogonalProjectionOnto z : Space)‖ = _
    rw [h,norm_smul,hν,mul_one]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [splittingMap_apply,WithLp.prod_norm_sq_eq_of_L2,
    Submodule.norm_sq_eq_add_norm_sq_projection z (ℝ ∙ ν),h₁]
  change ‖-⟪ν,z⟫‖ ^ 2 + _ = _
  rw [norm_neg]
  rfl

include hν hK in
theorem splittingMap_surjective : Function.Surjective (splittingMap ν K) := fun q => by
  subst hK
  have hz : ⟪ν,(q.snd : Space)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    q.snd.property
  refine ⟨q.snd.val - q.fst • ν,?_⟩
  have h₁ : ⟪ν,q.snd.val - q.fst • ν⟫ = -q.fst := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hν,hz]
    ring
  have h₂ : (ℝ ∙ ν)ᗮ.orthogonalProjectionOnto (q.snd.val - q.fst • ν) = q.snd := by
    rw [map_sub,map_smul,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,smul_zero,sub_zero]
  rw [splittingMap_apply,h₁,h₂,neg_neg]
  rfl

/-- The orthogonal splitting `z ↦ (-⟨ν,z⟩,pr_{ν^⊥}z)` of `ℝ³`. -/
def splitting : Space ≃ₗᵢ[ℝ] WithLp 2 (ℝ × K) :=
  LinearIsometryEquiv.ofSurjective ⟨splittingMap ν K,splittingMap_norm hν hK⟩
    (splittingMap_surjective hν hK)

theorem splitting_apply (z : Space) :
    splitting hν hK z = WithLp.toLp 2 (-⟪ν,z⟫,K.orthogonalProjectionOnto z) := rfl

end Splitting

/-! ### Projections of a perturbed affine phase -/

section Projection
variable {u : Space → ℝ} (hu : ContDiff ℝ ∞ u) {ν : Space} (hν : ‖ν‖ = 1)
  {K : Submodule ℝ Space} (hK : K = (ℝ ∙ ν)ᗮ) {b : ℝ} (hb₀ : 0 ≤ b) (hb : b < 1)
  (h : ∀ x, ‖fderiv ℝ u x - innerSL ℝ ν‖ ≤ b)
include hu hν hK hb₀ hb h

/-- The projection `x ↦ (-u(x),pr_{ν^⊥}x)` is a diffeomorphism if `du` differs from `ν` by at most
`b < 1`. The differentials of the map and of its inverse are at most `1 + b` and `(1 - b)⁻¹`. -/
theorem exists_projection : ∃ Φ : Space ≃ₘ[ℝ] WithLp 2 (ℝ × K),
    (∀ x, Φ x = WithLp.toLp 2 (-u x,K.orthogonalProjectionOnto x)) ∧
      (∀ x, ‖fderiv ℝ Φ x‖ ≤ 1 + b) ∧ ∀ q, ‖fderiv ℝ Φ.symm q‖ ≤ (1 - b)⁻¹ := by
  let f : Space → Space := fun x => (u x - ⟪ν,x⟫) • ν
  have hl : ContDiff ℝ ∞ fun x => u x - ⟪ν,x⟫ := hu.sub (innerSL ℝ ν).contDiff
  have hf : ContDiff ℝ ∞ f := hl.smul contDiff_const
  have hd (x : Space) : ‖fderiv ℝ f x‖ ≤ b := by
    have h₁ : HasFDerivAt (fun x => u x - ⟪ν,x⟫) (fderiv ℝ u x - innerSL ℝ ν) x :=
      (hu.differentiable (by simp) x).hasFDerivAt.sub (innerSL ℝ ν).hasFDerivAt
    rw [(h₁.smul_const ν).fderiv,ContinuousLinearMap.norm_smulRight_apply,hν,mul_one]
    exact h x
  obtain ⟨Q,hQ₁,hQ₂,hQ,-,hi,-⟩ := global_inverse hf hb₀ hb hd
  let F : Space ≃ₘ[ℝ] Space :=
    { toFun := id + f
      invFun := Q
      left_inv := hQ₁
      right_inv := hQ₂
      contMDiff_toFun := (contDiff_id.add hf).contMDiff
      contMDiff_invFun := hQ.contMDiff }
  let Φ := F.trans (splitting hν hK).toContinuousLinearEquiv.toDiffeomorph
  have hF (x : Space) : HasFDerivAt F (ContinuousLinearMap.id ℝ Space + fderiv ℝ f x) x :=
    (hasFDerivAt_id x).add (hf.differentiable (by simp) x).hasFDerivAt
  have hFs (x : Space) : fderiv ℝ (id + f) x = ContinuousLinearMap.id ℝ Space + fderiv ℝ f x :=
    (hF x).fderiv
  refine ⟨Φ,fun x => ?_,fun x => ?_,fun q => ?_⟩
  · change splitting hν hK (x + (u x - ⟪ν,x⟫) • ν) = _
    have h₁ : ⟪ν,x + (u x - ⟪ν,x⟫) • ν⟫ = u x := by
      rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hν]
      ring
    have h₂ : K.orthogonalProjectionOnto (x + (u x - ⟪ν,x⟫) • ν) =
        K.orthogonalProjectionOnto x := by
      subst hK
      rw [map_add,map_smul,
        Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,smul_zero,
        add_zero]
    rw [splitting_apply,h₁,h₂]
  · have hc : HasFDerivAt Φ ((splitting hν hK).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ Space + fderiv ℝ f x)) x :=
      ((splitting hν hK).toContinuousLinearEquiv.hasFDerivAt).comp x (hF x)
    rw [hc.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v => ?_
    refine ((splitting hν hK).norm_map _).trans_le ?_
    refine (norm_add_le _ _).trans ?_
    rw [add_mul,one_mul]
    exact add_le_add_right ((fderiv ℝ f x).le_of_opNorm_le (hd x) v) _
  · let y := (splitting hν hK).symm q
    have hy : F (Q y) = y := hQ₂ y
    have hinv : HasFDerivAt Q (fderiv ℝ Q y) y := (hQ.differentiable (by simp) y).hasFDerivAt
    have hone : (fderiv ℝ (id + f) (Q y)).inverse = fderiv ℝ Q y := by
      have h₁ : (fderiv ℝ Q y).comp (fderiv ℝ (id + f) (Q y)) = ContinuousLinearMap.id ℝ Space := by
        have hi' : HasFDerivAt Q (fderiv ℝ Q y) (F (Q y)) := by rwa [hy]
        have hz := hi'.comp (Q y) (hF (Q y))
        rw [show Q ∘ F = id from funext hQ₁] at hz
        rw [hFs]
        exact hz.unique (hasFDerivAt_id _)
      have h₂ : (fderiv ℝ (id + f) (Q y)).comp (fderiv ℝ Q y) = ContinuousLinearMap.id ℝ Space := by
        have hz := (hF (Q y)).comp y hinv
        rw [show F ∘ Q = id from funext hQ₂] at hz
        rw [hFs]
        exact hz.unique (hasFDerivAt_id _)
      exact ContinuousLinearMap.inverse_eq h₂ h₁
    have hc : HasFDerivAt Φ.symm ((fderiv ℝ Q y).comp
        (splitting hν hK).symm.toContinuousLinearEquiv.toContinuousLinearMap) q :=
      hinv.comp q (splitting hν hK).symm.toContinuousLinearEquiv.hasFDerivAt
    rw [hc.fderiv,← hone]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (by linarith)) fun v => ?_
    refine ((fderiv ℝ (id + f) (Q y)).inverse.le_of_opNorm_le (hi (Q y)).1 _).trans_eq ?_
    exact congrArg ((1 - b)⁻¹ * ·) ((splitting hν hK).symm.norm_map v)

end Projection

/-! ### Plane coordinates -/

section Coordinates
local notation "R₂" => EuclideanSpace ℝ (Fin 2)
variable {θ : Sphere} (a : AngularBasis θ)

/-- An orthonormal basis of `ω^⊥` identifies `ℝ × ℝ²` with `ℝ × ω^⊥`. -/
def planeLabels : (ℝ × R₂) ≃L[ℝ] WithLp 2 (ℝ × planeAt θ) :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr a.repr.symm.toContinuousLinearEquiv).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (planeAt θ)).symm

theorem planeLabels_apply (q : ℝ × R₂) :
    planeLabels a q = WithLp.toLp 2 (q.1,a.repr.symm q.2) := rfl

theorem planeLabels_symm (r : ℝ) (y : planeAt θ) :
    (planeLabels a).symm (WithLp.toLp 2 (r,y)) = (r,a.repr y) := rfl

/-- The identification keeps the Euclidean norms. -/
theorem planeLabels_norm (q : ℝ × R₂) : ‖planeLabels a q‖ = ‖join q‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2,join_norm]
  change ‖q.1‖ ^ 2 + ‖a.repr.symm q.2‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map,Real.norm_eq_abs,sq_abs]

end Coordinates

/-! ### The lemma -/

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The differential of the seed is close to its affine value, for all sizes up to a threshold. -/
theorem seed_close (P : Preparation p) : ∃ ag : ℝ, ag ∈ Ioc 0 P.threshold ∧
    ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold), D.d.η.toReal ≤ ag →
      ∀ (w : Sphere) (x : Space),
        ‖fderiv ℝ (fun y => P.U D hs (y,w)) x - innerSL ℝ w.val‖ ≤ 1/4 := by
  obtain ⟨L,δ,hL,hδ,hLδ,H⟩ := InitialCap.bridge_seed P.seed
  refine ⟨δ,hδ,fun D hs hd w x => ?_⟩
  rcases (ENNReal.toReal_nonneg : 0 ≤ D.d.η.toReal).eq_or_lt with hz | hz
  · have hu : (fun y => P.U D hs (y,w)) = fun y => flat (y,w) :=
      funext fun y => P.U_zero D hs hz.symm y w
    have hf : fderiv ℝ (fun y => flat (y,w)) x = innerSL ℝ w.val := InitialCap.flat_Dx w x
    rw [hu,hf,sub_self,norm_zero]
    norm_num
  · obtain ⟨r,R,hR⟩ := H D hs P.basis hz hd
    exact (hR.close w x).trans hR.small

/-- **Lemma** `st:fe152-1:projections`. For a common cap preparation there are `a_g ∈ (0,ε_g]` and
`D_g ≥ 1` such that for every cap input of size at most `a_g`, including zero, every sign and every
angle the map `x ↦ (-U(x,-σω),pr_{ω^⊥}x)` is a smooth diffeomorphism of `ℝ³` onto `ℝ × ω^⊥` with the
Euclidean norm. Its differential and that of its inverse have operator norms at most `D_g`. -/
theorem cap_projections (P : Preparation p) : ∃ ag Dg : ℝ, ag ∈ Ioc 0 P.threshold ∧ 1 ≤ Dg ∧
    ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold), D.d.η.toReal ≤ ag →
      ∀ (σ : Sign) (θ : Sphere), ∃ Φ : Space ≃ₘ[ℝ] WithLp 2 (ℝ × planeAt θ),
        (∀ x, Φ x = WithLp.toLp 2 (-P.U D hs (x,seedArgument σ θ),
          (planeAt θ).orthogonalProjectionOnto x)) ∧
        (∀ x, ‖fderiv ℝ Φ x‖ ≤ Dg) ∧ ∀ q, ‖fderiv ℝ Φ.symm q‖ ≤ Dg := by
  obtain ⟨ag,ha,H⟩ := seed_close P
  refine ⟨ag,4/3,ha,by norm_num,fun D hs hd σ θ => ?_⟩
  obtain ⟨Φ,h₁,h₂,h₃⟩ := exists_projection
    (InitialCap.phase_smooth (P.seed.smooth D hs P.basis) (seedArgument σ θ))
    (mem_sphere_zero_iff_norm.mp (seedArgument σ θ).property)
    ((seedArgument_plane σ θ).symm.trans (Angular.planeAt_eq _)) (by norm_num) (by norm_num)
    (H D hs hd (seedArgument σ θ))
  exact ⟨Φ,h₁,fun x => (h₂ x).trans (by norm_num),fun q => (h₃ q).trans (by norm_num)⟩

/-- The cap projections in an orthonormal basis of `ω^⊥`, as initial graph labels. -/
theorem cap_projection_labels (P : Preparation p) : ∃ ag Dg : ℝ, ag ∈ Ioc 0 P.threshold ∧ 1 ≤ Dg ∧
    ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold), D.d.η.toReal ≤ ag →
      ∀ (σ : Sign) (θ : Sphere) (a : AngularBasis θ), ∃ g : FaceLabels ≃ₘ[ℝ] Space,
        (∀ x, g.symm x = (-P.U D hs (x,seedArgument σ θ),planeCoordinates a x)) ∧
        (∀ q w, ‖fderiv ℝ g q w‖ ≤ Dg * ‖join w‖) ∧
          ∀ x v, ‖join (fderiv ℝ g.symm x v)‖ ≤ Dg * ‖v‖ := by
  obtain ⟨ag,Dg,ha,hD,H⟩ := cap_projections P
  refine ⟨ag,Dg,ha,hD,fun D hs hd σ θ a => ?_⟩
  obtain ⟨Φ,h₁,h₂,h₃⟩ := H D hs hd σ θ
  let E := planeLabels a
  refine ⟨E.toDiffeomorph.trans Φ.symm,fun x => ?_,fun q w => ?_,fun x v => ?_⟩
  · change E.symm (Φ x) = _
    rw [h₁,planeLabels_symm,planeCoordinates_eq]
  · have hc := (Φ.symm.contDiff.differentiable (by simp) (E q)).hasFDerivAt.comp q E.hasFDerivAt
    have he : fderiv ℝ (E.toDiffeomorph.trans Φ.symm) q w = fderiv ℝ Φ.symm (E q) (E w) :=
      DFunLike.congr_fun hc.fderiv w
    rw [he,← planeLabels_norm a w]
    exact (fderiv ℝ Φ.symm (E q)).le_of_opNorm_le (h₃ _) _
  · have hc := E.symm.hasFDerivAt.comp x (Φ.contDiff.differentiable (by simp) x).hasFDerivAt
    have he : fderiv ℝ (E.toDiffeomorph.trans Φ.symm).symm x v = E.symm (fderiv ℝ Φ x v) :=
      DFunLike.congr_fun hc.fderiv v
    rw [he,← planeLabels_norm a,E.apply_symm_apply]
    exact (fderiv ℝ Φ x).le_of_opNorm_le (h₂ x) v

end Curvature.Strategy.Provisional
