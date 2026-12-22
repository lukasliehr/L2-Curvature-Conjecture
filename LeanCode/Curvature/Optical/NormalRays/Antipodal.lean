import Curvature.Optical.NormalData

/-!
# Antipodal change of the initial chart

Lemma `st:fm031-2:antipodal`. Transport the angular differential
through the differential of inclusion before taking its dual.
The induced map of phase spaces preserves both differential
bounds with the same constants.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.NormalData

open Angular (Sphere Space planeAt identifyPlane tangentIncl roundDifferential)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 550000

local notation "M" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

theorem antipodal_derivative (w : Sphere) (v : planeAt w) :
    (roundDifferential Neg.neg w v : Space) = -v.val := by
  obtain ⟨u,rfl⟩ := (identifyPlane w).surjective v
  rw [Angular.roundDifferential_apply,Angular.identifyPlane_coe,Angular.identifyPlane_coe]
  let j := (Subtype.val : Sphere → Space)
  have hj : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ j := contMDiff_coe_sphere
  have hn : ContMDiff (𝓡 2) (𝓡 2) ∞ (Neg.neg : Sphere → Sphere) := contMDiff_neg_sphere
  have h := mfderiv_comp_apply w ((hj (-w)).mdifferentiableAt (by simp))
    ((hn w).mdifferentiableAt (by simp)) u
  rw [show j ∘ Neg.neg = -j from rfl,mfderiv_neg] at h
  exact h.symm

def antipodalTangent (w : Sphere) : planeAt w ≃ₗᵢ[ℝ] planeAt (-w) := by
  let L : planeAt w →ₗ[ℝ] planeAt (-w) := roundDifferential Neg.neg w
  have hi : Function.Injective L := by
    intro u v h
    apply Subtype.ext
    exact neg_injective ((antipodal_derivative w u).symm.trans
      ((congrArg Subtype.val h).trans (antipodal_derivative w v)))
  exact { LinearEquiv.ofInjectiveOfFinrankEq L hi (by simp [Angular.planeAt_finrank]) with
    norm_map' := fun v => (congrArg norm (antipodal_derivative w v)).trans (norm_neg _) }

theorem antipodalTangent_apply (w : Sphere) (v : TangentSpace (𝓡 2) w) :
    antipodalTangent w (identifyPlane w v) =
      identifyPlane (-w) (mfderiv (𝓡 2) (𝓡 2) Neg.neg w v) :=
  Angular.roundDifferential_apply Neg.neg w v

private def signedDual {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃ₗᵢ[ℝ] F) :
    (F →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (E →L[ℝ] ℝ) where
  toFun η := -(η.comp (L : E →L[ℝ] F))
  invFun η := -(η.comp (L.symm : F →L[ℝ] E))
  left_inv η := by
    ext v
    change - -η (L (L.symm v)) = η v
    rw [L.apply_symm_apply,neg_neg]
  right_inv η := by
    ext v
    change - -η (L.symm (L v)) = η v
    rw [L.symm_apply_apply,neg_neg]
  map_add' u v := by ext x; exact neg_add _ _
  map_smul' c u := by ext x; exact (smul_neg c (u (L x))).symm
  norm_map' η := (norm_neg _).trans (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _)

def antipodalDual (w : Sphere) : (planeAt (-w) →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (planeAt w →L[ℝ] ℝ) :=
  signedDual (antipodalTangent w)

def antipodalChart (w : Sphere) : PhaseSpace (-w) ≃ₗᵢ[ℝ] PhaseSpace w :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ) (antipodalDual w)

theorem antipodalChart_apply (w : Sphere) (u : PhaseSpace (-w)) :
    antipodalChart w u =
      WithLp.toLp 2 (-u.fst,-u.snd.comp (antipodalTangent w : planeAt w →L[ℝ] planeAt (-w))) := rfl

variable {a : Seed} (ha : ContMDiff M 𝓘(ℝ,ℝ) ∞ a)

include ha

theorem antipodal_angular (w : Sphere) (x : Space) :
    angular (signed a minus) w x = antipodalDual w (angular a (-w) x) := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := (identifyPlane w).surjective v
  let b : Sphere → ℝ := fun y => a (x,y)
  have hb : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ b := ha.comp (contMDiff_const.prodMk contMDiff_id)
  have hn : ContMDiff (𝓡 2) (𝓡 2) ∞ (Neg.neg : Sphere → Sphere) := contMDiff_neg_sphere
  have he := mfderiv_comp_apply w ((hb (-w)).mdifferentiableAt (by simp))
    ((hn w).mdifferentiableAt (by simp)) u
  rw [angular_apply,signed_minus]
  change mfderiv (𝓡 2) 𝓘(ℝ,ℝ) (-(b ∘ Neg.neg)) w u =
    -angular a (-w) x (antipodalTangent w (identifyPlane w u))
  rw [mfderiv_neg,neg_apply,antipodalTangent_apply,angular_apply]
  exact congrArg (fun r : ℝ => -r) he

theorem antipodal_phaseMap (w : Sphere) :
    phaseMap (signed a minus) w = antipodalChart w ∘ phaseMap a (-w) := by
  funext x
  rw [phaseMap,antipodal_angular ha,signed_minus]
  rfl

omit ha in
private theorem push_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃ₗᵢ[ℝ] F) (g : Space → E) (x : Space) :
    fderiv ℝ (L ∘ g) x = (L : E →L[ℝ] F).comp (fderiv ℝ g x) := L.comp_fderiv

theorem antipodal_spatial (w : Sphere) (x : Space) :
    fderiv ℝ (phaseMap (signed a minus) w) x =
      (antipodalChart w : PhaseSpace (-w) →L[ℝ] PhaseSpace w).comp
        (fderiv ℝ (phaseMap a (-w)) x) := by
  rw [antipodal_phaseMap ha]
  exact push_fderiv (E := PhaseSpace (-w)) (F := PhaseSpace w) (antipodalChart w) _ x

theorem antipodal_norm (w : Sphere) (x v : Space) :
    ‖fderiv ℝ (phaseMap (signed a minus) w) x v‖ = ‖fderiv ℝ (phaseMap a (-w)) x v‖ := by
  rw [antipodal_spatial ha,ContinuousLinearMap.comp_apply]
  exact (antipodalChart w).norm_map _

omit ha in
private theorem transfer {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃ₗᵢ[ℝ] F) (e : Space ≃ₘ[ℝ] E) :
    ∃ f : Space ≃ₘ[ℝ] F, ⇑f = L ∘ e ∧
      (∀ x, ‖fderiv ℝ f x‖ = ‖fderiv ℝ e x‖) ∧
      ∀ y, ‖fderiv ℝ f.symm y‖ = ‖fderiv ℝ e.symm (L.symm y)‖ := by
  refine ⟨e.trans L.toContinuousLinearEquiv.toDiffeomorph,rfl,fun x => ?_,fun y => ?_⟩
  · change ‖fderiv ℝ (L ∘ e) x‖ = _
    rw [L.comp_fderiv,ContinuousLinearMap.opNorm_linearIsometryEquiv_comp]
  change ‖fderiv ℝ (e.symm ∘ L.symm.toContinuousLinearEquiv) y‖ = _
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ L.symm

theorem antipodal_diffeomorph (w : Sphere) (e : Space ≃ₘ[ℝ] PhaseSpace (-w))
    (he : ⇑e = phaseMap a (-w)) :
    ∃ f : Space ≃ₘ[ℝ] PhaseSpace w, ⇑f = phaseMap (signed a minus) w ∧
      (∀ K, DifferentialBound e K → DifferentialBound f K) ∧
      ∀ K, DifferentialBound e.symm K → DifferentialBound f.symm K := by
  obtain ⟨f,hf,hx,hy⟩ := transfer (E := PhaseSpace (-w)) (F := PhaseSpace w) (antipodalChart w) e
  exact ⟨f,hf.trans (by rw [he,antipodal_phaseMap ha]),
    fun _ h x => (hx x).trans_le (h x),fun _ h y => (hy y).trans_le (h _)⟩

theorem signed_charts {K : ℝ} (h : ChartBounds a K) (σ : Sign) : ChartBounds (signed a σ) K := by
  rcases signs σ with rfl | rfl
  · rwa [signed_plus]
  intro w
  obtain ⟨e,he,h₁,h₂⟩ := h (-w)
  obtain ⟨f,hf,hx,hy⟩ := antipodal_diffeomorph ha w e he
  exact ⟨f,hf,hx K h₁,hy K h₂⟩

end Curvature.Optical.NormalData
