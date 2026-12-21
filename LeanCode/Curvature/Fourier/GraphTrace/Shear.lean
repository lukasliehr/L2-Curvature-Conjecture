import Curvature.Fourier.GraphTrace.Representative

/-!
# Flattening a smooth Lipschitz graph

The shear preserves product volume by translation on each line.
Its extra derivative array has Euclidean norm at most the Lipschitz
constant times the time partial. No derivative loss depends on the
size of the height itself.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real ContDiff Topology Distributions RealInnerProductSpace
noncomputable section

namespace Curvature.Fourier.GraphTrace
open Sobolev (L2Class Domain Hs axis Gradient classicalGradient)
open HyperplaneTrace (Test Model time prepend_space prepend_axis)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {σ : Domain d → ℝ} {L : ℝ≥0}

def horizontal (d : ℕ) : Domain (1+d) →L[ℝ] Domain d :=
  (ContinuousLinearMap.snd ℝ ℝ (Domain d)).comp (prependTime d).symm.toContinuousLinearMap

theorem horizontal_apply (t : ℝ) (y : Domain d) : horizontal d (prependTime d (t,y)) = y :=
  congrArg Prod.snd ((prependTime d).symm_apply_apply (t,y))

theorem horizontal_bound (d : ℕ) : ‖horizontal d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  obtain ⟨⟨t,y⟩,rfl⟩ := (prependTime d).surjective x
  rw [horizontal_apply,one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_add,
    Fin.sum_univ_one,prependTime_first]
  simp_rw [prepend_space]
  exact le_add_of_nonneg_left (sq_nonneg _)

def shear (σ : Domain d → ℝ) (x : Domain (1+d)) :=
  x + σ (horizontal d x) • axis (time d)

theorem shear_apply (σ : Domain d → ℝ) (t : ℝ) (y : Domain d) :
    shear σ (prependTime d (t,y)) = prependTime d (t + σ y,y) := by
  rw [shear,horizontal_apply,← prepend_axis,← map_smul,← map_add]
  simp

theorem shear_smooth (hs : ContDiff ℝ ∞ σ) : ContDiff ℝ ∞ (shear σ) :=
  contDiff_id.add ((hs.comp (horizontal d).contDiff).smul contDiff_const)

theorem shear_preserving (hσ : Measurable σ) : MeasurePreserving (shear σ) volume volume := by
  let S : ℝ × Domain d → ℝ × Domain d := fun p => (p.1 + σ p.2,p.2)
  have hm : Measurable S := (measurable_fst.add (hσ.comp measurable_snd)).prodMk measurable_snd
  have hp : MeasurePreserving S (volume.prod volume) (volume.prod volume) := by
    refine ⟨hm,?_⟩
    ext A hA
    rw [Measure.map_apply hm hA,Measure.prod_apply_symm (hm hA),Measure.prod_apply_symm hA]
    refine lintegral_congr fun y => ?_
    exact (measurePreserving_add_right volume (σ y)).measure_preimage
      ((measurable_id.prodMk measurable_const) hA).nullMeasurableSet
  have hi := measurePreserving_prependTime d
  have he : shear σ = prependTime d ∘ S ∘ (prependTime d).symm := by
    funext x
    obtain ⟨⟨t,y⟩,rfl⟩ := (prependTime d).surjective x
    rw [shear_apply,Function.comp_apply,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]
  rw [he]
  exact hi.comp (hp.comp (hi.symm (prependTime d).toHomeomorph.toMeasurableEquiv))

def shearHomeo (hs : ContDiff ℝ ∞ σ) : Domain (1+d) ≃ₜ Domain (1+d) where
  toFun := shear σ
  invFun := shear (-σ)
  left_inv x := by
    obtain ⟨⟨t,y⟩,rfl⟩ := (prependTime d).surjective x
    simp [shear_apply]
  right_inv x := by
    obtain ⟨⟨t,y⟩,rfl⟩ := (prependTime d).surjective x
    simp [shear_apply]
  continuous_toFun := (shear_smooth hs).continuous
  continuous_invFun := (shear_smooth hs.neg).continuous

private theorem gradient_bound (l : Domain (1+d) →L[ℝ] ℝ) :
    ∑ i, ‖l (axis i)‖^2 = ‖l‖^2 := by
  let v : Domain (1+d) := WithLp.toLp 2 fun i => l (axis i)
  have he : l = innerSL ℝ v := by
    ext x
    change l x = ⟪v,x⟫
    conv_lhs => rw [← Sobolev.sum_coord_axis x]
    conv_rhs => rw [← Sobolev.sum_coord_axis x]
    simp only [map_sum,map_smul,smul_eq_mul,inner_sum,real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => by simp [v,axis,EuclideanSpace.inner_single_right]
  conv_rhs => rw [he,innerSL_apply_norm,EuclideanSpace.real_norm_sq_eq]
  simp only [v,Real.norm_eq_abs,sq_abs]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝕜 X : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]

def pullTest (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (hs : ContDiff ℝ ∞ σ) : Test (1+d) E →ₗ[𝕜] Test (1+d) E where
  toFun φ := ⟨φ ∘ shear σ,φ.contDiff.comp (shear_smooth hs),
    φ.hasCompactSupport.comp_homeomorph (shearHomeo hs),subset_univ _⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem chain_bound (hs : ContDiff ℝ ∞ σ) (hl : LipschitzWith L σ)
    (φ : Test (1+d) E) (x : Domain (1+d)) :
    ‖classicalGradient (φ ∘ shear σ) x‖ ≤
      (1+(L:ℝ)) * ‖classicalGradient φ (shear σ x)‖ := by
  let l := (fderiv ℝ σ (horizontal d x)).comp (horizontal d)
  let v := classicalGradient φ (shear σ x)
  let w : Gradient (1+d) E := WithLp.toLp 2 fun i => l (axis i) • v (time d)
  have hℓ : ‖l‖ ≤ L :=
    (ContinuousLinearMap.opNorm_comp_le ..).trans ((mul_le_mul
      (norm_fderiv_le_of_lipschitz ℝ hl) (horizontal_bound d) (norm_nonneg _) (by positivity)).trans_eq
        (mul_one _))
  have hw : ‖w‖ ≤ L * ‖v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Sobolev.gradient_norm_sq]
    change (∑ i, ‖l (axis i) • v (time d)‖^2) ≤ _
    simp_rw [norm_smul,mul_pow]
    rw [← Finset.sum_mul,gradient_bound]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hℓ 2)
      (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le v _) 2) (sq_nonneg _) (sq_nonneg _)
  have hd : HasFDerivAt (σ ∘ horizontal d) l x :=
    (hs.differentiable (by simp) _).hasFDerivAt.comp x (horizontal d).hasFDerivAt
  have hF := (hasFDerivAt_id (𝕜 := ℝ) x).add (hd.smul_const (axis (time d)))
  have he : classicalGradient (φ ∘ shear σ) x = v + w := by
    apply PiLp.ext
    intro i
    change fderiv ℝ (φ ∘ shear σ) x (axis i) = v i + l (axis i) • v (time d)
    have h := DFunLike.congr_fun
      ((φ.contDiff.differentiable (by simp) (shear σ x)).hasFDerivAt.comp x hF).fderiv (axis i)
    exact h.trans (by simp only [ContinuousLinearMap.comp_apply,add_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,map_add,map_smul]; rfl)
  rw [he,add_mul,one_mul]
  exact (norm_add_le ..).trans (add_le_add le_rfl hw)

variable (M : Model 𝕜 (1+d) E X) [CompleteSpace E]

theorem pull_test_bound (hs : ContDiff ℝ ∞ σ) (hl : LipschitzWith L σ)
    (φ : Test (1+d) E) :
    ‖M.core (pullTest 𝕜 hs φ)‖ ≤ (1+(L:ℝ)) * ‖M.core φ‖ := by
  have hp := shear_preserving hs.continuous.measurable
  have hc := Sobolev.classicalGradient_continuous (φ.contDiff.of_le (by simp))
  have hg := Sobolev.classicalGradient_memLp (φ.contDiff.of_le (by simp)) φ.hasCompactSupport 2
  have ht : eLpNorm (pullTest 𝕜 hs φ) 2 volume = eLpNorm φ 2 volume :=
    eLpNorm_comp_measurePreserving φ.continuous.aestronglyMeasurable hp
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume)
    (g := classicalGradient φ ∘ shear σ) (f := classicalGradient (pullTest 𝕜 hs φ))
    (Eventually.of_forall (chain_bound hs hl φ)) 2
  rw [eLpNorm_comp_measurePreserving hc.aestronglyMeasurable hp] at he
  have hd := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.2.ne) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hd
  apply le_of_sq_le_sq _ (by positivity)
  rw [M.norm_core,mul_pow,M.norm_core,ht,mul_add]
  exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right L.coe_nonneg)))
    ((pow_le_pow_left₀ ENNReal.toReal_nonneg hd 2).trans_eq (mul_pow ..))

variable [CompleteSpace X]

def pull (hs : ContDiff ℝ ∞ σ) : X →L[𝕜] X :=
  (M.core.comp (pullTest 𝕜 hs)).extendOfNorm M.core

theorem pull_core (hs : ContDiff ℝ ∞ σ) (hl : LipschitzWith L σ) (φ : Test (1+d) E) :
    pull M hs (M.core φ) = M.core (pullTest 𝕜 hs φ) :=
  LinearMap.extendOfNorm_eq M.dense ⟨_,pull_test_bound M hs hl⟩ φ

theorem pull_bound (hs : ContDiff ℝ ∞ σ) (hl : LipschitzWith L σ) :
    ‖pull M hs‖ ≤ 1 + (L:ℝ) :=
  LinearMap.opNorm_extendOfNorm_le M.dense (by positivity) (pull_test_bound M hs hl)

theorem pull_ae (hs : ContDiff ℝ ∞ σ) (hl : LipschitzWith L σ) (u : X) :
    ⇑(M.read (pull M hs u)) =ᵐ[volume] M.read u ∘ shear σ := by
  have hp := shear_preserving hs.continuous.measurable
  let A : L2Class (1+d) E →L[𝕜] L2Class (1+d) E :=
    (Lp.compMeasurePreservingₗᵢ 𝕜 _ hp).toContinuousLinearMap
  have he : M.read.comp (pull M hs) = A.comp M.read := by
    apply M.unique
    intro φ
    rw [ContinuousLinearMap.comp_apply,pull_core M hs hl,ContinuousLinearMap.comp_apply]
    exact Lp.ext ((M.value _).trans ((hp.quasiMeasurePreserving.ae_eq_comp
      (M.value φ)).symm.trans (Lp.coeFn_compMeasurePreserving _ hp).symm))
  rw [show M.read (pull M hs u) = A (M.read u) from DFunLike.congr_fun he u]
  exact Lp.coeFn_compMeasurePreserving _ hp

end Curvature.Fourier.GraphTrace
