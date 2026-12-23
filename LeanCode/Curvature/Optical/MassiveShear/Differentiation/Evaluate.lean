import Curvature.Optical.MassiveShear.Differentiation.Values
import Curvature.Sobolev.Compatibility

/-!
# Evaluation of a translation orbit

For `st:a19-massive-shear:differentiation`. The functional `g ↦ ((1-Δ)⁻¹g)(0)` is bounded on `L²`
of the plane. Applied to `(1-Δ_a)` of the orbit it returns the value of the continuous
representative at the displacement `a`. Derivatives of the orbit are represented by the derivatives
of this value.
-/

open Filter MeasureTheory FourierTransform Set
open scoped ENNReal Real Topology ContDiff
noncomputable section

namespace Curvature.Optical.MassiveShear.Differentiation

open Sharp (X)
open Sobolev (L2Class Hs kernel axis embeddingConstant kernel_integral_congr)

section Evaluation

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The class `(1-Δ)⁻¹g` of order two. -/
def raise : L2Class 2 W ≃ₗᵢ[ℂ] Hs 2 2 W := (Lp.fourierTransformₗᵢ X W).trans (Hs.store 2 2 W).symm

theorem raise_frequency (g : L2Class 2 W) (ξ : X) :
    (raise g).frequency ξ = Sobolev.weight ξ ^ (-(2:ℝ)) • (𝓕 g : L2Class 2 W) ξ := rfl

theorem two_large : ((2:ℕ) : ℝ) / 2 < 2 := by norm_num

/-- The value of `(1-Δ)⁻¹g` at the origin. -/
def evaluate : L2Class 2 W →L[ℂ] W :=
  LinearMap.mkContinuous
    { toFun := fun g => (raise g).representative 0
      map_add' := fun g h => by
        have hg := Sobolev.integrable_kernel_smul
          (Hs.frequency_integrable two_large (raise g)) (2 * π) 0
        have hh := Sobolev.integrable_kernel_smul
          (Hs.frequency_integrable two_large (raise h)) (2 * π) 0
        rw [map_add,Hs.representative_integral,Hs.representative_integral,
          Hs.representative_integral,kernel_integral_congr (Hs.frequency_add _ _),
          ← integral_add hg hh]
        exact integral_congr_ae (.of_forall fun ξ => smul_add _ _ _)
      map_smul' := fun c g => by
        rw [map_smul,Hs.representative_integral,Hs.representative_integral,
          kernel_integral_congr (Hs.frequency_smul _ _),RingHom.id_apply,← integral_smul]
        exact integral_congr_ae (.of_forall fun ξ => smul_comm _ _ _) }
    (embeddingConstant 2 2).toReal fun g => by
      refine (Hs.representative_bound two_large (raise g) 0).trans_eq ?_
      rw [LinearIsometryEquiv.norm_map]

theorem evaluate_apply (g : L2Class 2 W) : evaluate g = (raise g).representative 0 := rfl

theorem evaluate_translate (a : X) (g : L2Class 2 W) :
    evaluate (translate a g) = (raise g).representative a := by
  rw [evaluate_apply,Hs.representative_integral,Hs.representative_integral]
  refine integral_congr_ae ?_
  filter_upwards [fourier_translate a g] with ξ hξ
  rw [raise_frequency,raise_frequency,hξ,smul_comm (Sobolev.weight ξ ^ (-(2:ℝ))),← mul_smul]
  congr 1
  simp only [kernel,inner_zero_right,real_inner_comm a ξ]
  simp

end Evaluation

variable {J Q W : Type} [TopologicalSpace J] [CompactSpace J] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {O : Set Q} {U : Q × X → C(J,L2Class 2 W)}

/-- The operator `1-Δ` in the displacement. -/
def step (U : Q × X → C(J,L2Class 2 W)) (p : Q × X) : C(J,L2Class 2 W) :=
  U p - ∑ i : Fin 2, dir (0,axis i) (dir (0,axis i) U) p

theorem Orbit.step (h : Orbit O U) (hO : IsOpen O) : Orbit O (step U) where
  smooth := h.smooth.sub (ContDiffOn.sum fun i _ => ((h.dir hO _).dir hO _).smooth)
  action q hq a t := by
    have h₁ (i : Fin 2) := ((h.dir hO (0,axis i)).dir hO (0,axis i)).action q hq a t
    simp only [Differentiation.step,ContinuousMap.sub_apply,ContinuousMap.sum_apply,h₁,
      h.action q hq a t,map_sub,map_sum]

/-- The evaluation of a family. -/
def valuePath [CompleteSpace W] (U : Q × X → C(J,L2Class 2 W)) (p : Q × X) : C(J,W) :=
  (evaluate (W := W)).compLeftContinuous ℂ J (step U p)

/-- The classical functions `F` represent the orbit `U`. -/
structure Represents (O : Set Q) (U : Q × X → C(J,L2Class 2 W)) (F : Q × X → C(J,W)) : Prop where
  orbit : Orbit O U
  smooth : ContDiffOn ℝ ∞ F (O ×ˢ univ)
  ae : ∀ q ∈ O, ∀ t, ⇑(U (q,0) t) =ᵐ[volume] fun y => F (q,y) t
  bounded : ∀ q ∈ O, ∃ C : ℝ, ∀ t y, ‖F (q,y) t‖ ≤ C

namespace Represents

variable {F : Q × X → C(J,W)}

theorem ae_shift (h : Represents O U F) {q : Q} (hq : q ∈ O) (a : X) (t : J) :
    ⇑(U (q,a) t) =ᵐ[volume] fun y => F (q,y+a) t := by
  rw [h.orbit.action q hq]
  exact translate_of (h.ae q hq t) a

variable [CompleteSpace W]

/-- A smooth orbit has a smooth representative. -/
theorem exists_of (h : Orbit O U) (hO : IsOpen O) : Represents O U (valuePath U) := by
  have hs := h.step hO
  have hv (q : Q) (hq : q ∈ O) (y : X) (t : J) : valuePath U (q,y) t =
      (raise (Differentiation.step U (q,0) t)).representative y := by
    rw [← evaluate_translate,← hs.action q hq]
    rfl
  refine ⟨h,?_,fun q hq t => ?_,fun q hq => ?_⟩
  · exact (((evaluate (W := W)).compLeftContinuous ℂ J).restrictScalars ℝ).contDiff.comp_contDiffOn
      hs.smooth
  · let g := Differentiation.step U (q,0) t
    have hf : (raise g).frequency =ᵐ[volume] (𝓕 (U (q,0) t) : L2Class 2 W) := by
      have h₁ (i : Fin 2) := (h.dir hO (0,axis i)).frequency hO i (p := (q,0)) hq t
      have h₂ (i : Fin 2) := h.frequency hO i (p := (q,0)) hq t
      have h₃ : (𝓕 g : L2Class 2 W) = 𝓕 (U (q,0) t) -
          (𝓕 (Differentiation.dir (0,axis 0) (Differentiation.dir (0,axis 0) U) (q,0) t) +
            𝓕 (Differentiation.dir (0,axis 1) (Differentiation.dir (0,axis 1) U) (q,0) t)) := by
        change (Lp.fourierTransformₗᵢ X W) g = _
        rw [show g = U (q,0) t -
          (Differentiation.dir (0,axis 0) (Differentiation.dir (0,axis 0) U) (q,0) t +
            Differentiation.dir (0,axis 1) (Differentiation.dir (0,axis 1) U) (q,0) t) by
              simp only [g,Differentiation.step,ContinuousMap.sub_apply,ContinuousMap.add_apply,
                Fin.sum_univ_two],map_sub,map_add]
        rfl
      filter_upwards [h₁ 0,h₁ 1,h₂ 0,h₂ 1,Lp.coeFn_sub (𝓕 (U (q,0) t) : L2Class 2 W)
        (𝓕 (Differentiation.dir (0,axis 0) (Differentiation.dir (0,axis 0) U) (q,0) t) +
          𝓕 (Differentiation.dir (0,axis 1) (Differentiation.dir (0,axis 1) U) (q,0) t)),
        Lp.coeFn_add (𝓕 (Differentiation.dir (0,axis 0) (Differentiation.dir (0,axis 0) U)
          (q,0) t) : L2Class 2 W) (𝓕 (Differentiation.dir (0,axis 1)
            (Differentiation.dir (0,axis 1) U) (q,0) t))] with ξ a₀ a₁ b₀ b₁ hs ha
      rw [raise_frequency,h₃,hs,Pi.sub_apply,ha,Pi.add_apply,a₀,a₁,b₀,b₁,
        ← smul_right_injective W (pow_pos (Sobolev.weight_pos ξ) 2).ne' |>.eq_iff,← mul_smul,
          Real.rpow_neg (Sobolev.weight_pos ξ).le,Real.rpow_two,
        mul_inv_cancel₀ (pow_pos (Sobolev.weight_pos ξ) 2).ne',one_smul,
        Sobolev.weight_sq_coordinates,Fin.sum_univ_two,← Complex.coe_smul,smul_smul,smul_smul,
        ← add_smul]
      nth_rw 1 [← one_smul ℂ ((𝓕 (U (q,0) t) : L2Class 2 W) ξ)]
      rw [← sub_smul]
      congr 1
      push_cast
      linear_combination (-(4 * (π:ℂ)^2 * ((ξ 0 : ℂ)^2 + (ξ 1 : ℂ)^2))) * Complex.I_sq
    have hp : Hs.physical (by norm_num : (0:ℝ) ≤ 2) (raise g) = U (q,0) t := by
      apply (Lp.fourierTransformₗᵢ X W).injective
      exact Lp.ext ((Hs.fourier_physical _ (raise g)).trans hf)
    rw [← hp]
    refine (Hs.representative_ae two_large (raise g) (by norm_num)).symm.trans ?_
    exact .of_forall fun y => (hv q hq y t).symm
  · refine ⟨(embeddingConstant 2 2).toReal * ‖Differentiation.step U (q,0)‖,fun t y => ?_⟩
    rw [hv q hq]
    refine (Hs.representative_bound two_large _ y).trans
      (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    rw [LinearIsometryEquiv.norm_map]
    exact (Differentiation.step U (q,0)).norm_coe_le_norm t

end Represents

end Curvature.Optical.MassiveShear.Differentiation
