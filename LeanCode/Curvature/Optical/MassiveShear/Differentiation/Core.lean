import Curvature.Optical.MassiveShear.Differentiation.Spaces
import Curvature.Sobolev.SchwartzDensity
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Solvability from test functions

For `st:a19-massive-shear:differentiation`. An a priori bound and dense range on compactly supported
smooth functions give unique solvability in `H¹`. Solvability is stable under perturbations of the
zero order coefficient that are small relative to the constant of the inverse.
-/

open Filter MeasureTheory FourierTransform Set
open scoped ENNReal Real Topology ContDiff SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Optical.MassiveShear.Differentiation

open Sharp (X)
open Sobolev (L2Class Hs axis)

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The norm of `H¹` is bounded by the norms of the value and of the derivatives. -/
theorem norm_le_partials (u : Hs 1 2 W) : ‖u‖ ≤ ‖value₁ u‖ + ∑ i, ‖grad₁ i u‖ := by
  let v : L2Class 2 W := 𝓕 (value₁ u)
  let g (i : Fin 2) : L2Class 2 W := 𝓕 (grad₁ i u)
  have hv : ‖v‖ = ‖value₁ u‖ := (Lp.fourierTransformₗᵢ X W).norm_map _
  have hg (i : Fin 2) : ‖g i‖ = ‖grad₁ i u‖ := (Lp.fourierTransformₗᵢ X W).norm_map _
  have hm (k : L2Class 2 W) : AEStronglyMeasurable (fun ξ => ‖k ξ‖) volume :=
    (Lp.aestronglyMeasurable k).norm
  have h₁ : eLpNorm u.stored 2 volume ≤ eLpNorm v 2 volume +
      (eLpNorm (g 0) 2 volume + eLpNorm (g 1) 2 volume) := by
    refine (eLpNorm_mono_ae (g := fun ξ => ‖v ξ‖ + (‖g 0 ξ‖ + ‖g 1 ξ‖)) ?_).trans
      ((eLpNorm_add_le (hm v) ((hm (g 0)).add (hm (g 1))) one_le_two).trans ?_)
    · filter_upwards [value₁_frequency u,grad₁_frequency 0 u,grad₁_frequency 1 u] with ξ e₀ e₁ e₂
      change (v : X → W) ξ = _ at e₀
      change (g 0 : X → W) ξ = _ at e₁
      change (g 1 : X → W) ξ = _ at e₂
      rw [e₀,e₁,e₂,← u.recover ξ,Real.rpow_one,norm_smul,norm_smul,norm_smul,
        Real.norm_of_nonneg (Sobolev.weight_pos ξ).le,
        Real.norm_of_nonneg (by positivity),← add_mul]
      nth_rw 2 [← one_mul ‖u.frequency ξ‖]
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h₂ (i : Fin 2) : ‖symbol i ξ‖ = 2 * π * |ξ i| := by
        rw [symbol,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
          Complex.norm_real,Complex.norm_ofNat,Real.norm_of_nonneg Real.pi_pos.le,
          Real.norm_eq_abs]
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [h₂,h₂,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs]
      have := Real.pi_pos
      nlinarith [abs_nonneg (ξ 0),abs_nonneg (ξ 1),mul_nonneg (mul_nonneg (sq_nonneg π)
        (abs_nonneg (ξ 0))) (abs_nonneg (ξ 1)),mul_nonneg this.le (abs_nonneg (ξ 0)),
        mul_nonneg this.le (abs_nonneg (ξ 1))]
    · rw [eLpNorm_norm]
      exact add_le_add_right ((eLpNorm_add_le (hm (g 0)) (hm (g 1)) one_le_two).trans_eq
        (by rw [eLpNorm_norm,eLpNorm_norm])) _
  rw [← hv,Fin.sum_univ_two,← hg,← hg]
  change ‖u.stored‖ ≤ _
  rw [Lp.norm_def,Lp.norm_def,Lp.norm_def,Lp.norm_def,
    ← ENNReal.toReal_add (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
    ← ENNReal.toReal_add (Lp.eLpNorm_ne_top _) (ENNReal.add_ne_top.mpr
      ⟨Lp.eLpNorm_ne_top _,Lp.eLpNorm_ne_top _⟩)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨Lp.eLpNorm_ne_top _,ENNReal.add_ne_top.mpr
    ⟨Lp.eLpNorm_ne_top _,Lp.eLpNorm_ne_top _⟩⟩) h₁

variable {U₀ : Type} [NormedAddCommGroup U₀] [NormedSpace ℝ U₀] (β : U₀ →L[ℝ] W →L[ℝ] W)

/-- The classical action of a first order system. -/
def action (A : Fin 2 → X → U₀) (B : X → U₀) (φ : X → W) (y : X) : W :=
  ∑ i, β (A i y) (fderiv ℝ φ y (axis i)) + β (B y) (φ y)

/-- The a priori bound and the dense range on test functions. -/
structure Core (A : Fin 2 → X → U₀) (B : X → U₀) (C : ℝ) : Prop where
  bound : ∀ φ : X → W, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    eLpNorm φ 2 volume + ∑ i, eLpNorm (fun y => fderiv ℝ φ y (axis i)) 2 volume ≤
      ENNReal.ofReal C * eLpNorm (action β A B φ) 2 volume
  dense : ∀ g : X → W, MemLp g 2 volume → ∀ δ : ℝ, 0 < δ → ∃ φ : X → W, ContDiff ℝ ∞ φ ∧
    HasCompactSupport φ ∧ eLpNorm (fun y => action β A B φ y - g y) 2 volume ≤ ENNReal.ofReal δ

theorem system_test (a : Fin 2 → X →ᵇ U₀) (b : X →ᵇ U₀) (φ : 𝓢(X,W)) :
    ⇑(system β a b (Hs.ofSchwartz 1 φ)) =ᵐ[volume] action β (fun i => a i) b φ := by
  refine (system_ae β a b _).trans ?_
  have h (i : Fin 2) : ⇑(grad₁ i (Hs.ofSchwartz 1 φ)) =ᵐ[volume]
      fun y => fderiv ℝ φ y (axis i) := by
    rw [grad₁_schwartz]
    exact (∂_{axis i} φ).coeFn_toLp 2
  filter_upwards [h 0,h 1,(value₁_schwartz φ ▸ φ.coeFn_toLp 2 volume :
    ⇑(value₁ (Hs.ofSchwartz 1 φ)) =ᵐ[volume] φ)] with y h₀ h₁ h₂
  simp only [action,Fin.sum_univ_two,h₀,h₁,h₂]

/-- The bound and the dense range on test functions give unique solvability. -/
theorem Core.solvable {A : Fin 2 → X → U₀} {B : X → U₀} {C : ℝ} (h : Core β A B C)
    {a : Fin 2 → X →ᵇ U₀} {b : X →ᵇ U₀} (ha : ∀ i y, a i y = A i y) (hb : ∀ y, b y = B y)
    (hC : 0 ≤ C) : Solvable β a b C := by
  have ha' : (fun i => (a i : X → U₀)) = A := funext fun i => funext (ha i)
  have hb' : (b : X → U₀) = B := funext hb
  have hD : Dense {u : Hs 1 2 W | ∃ φ : 𝓢(X,W), HasCompactSupport φ ∧ Hs.ofSchwartz 1 φ = u} :=
    Hs.dense_compact_physical (F := W) 1 2
  have h₀ (u : Hs 1 2 W) : ‖u‖ ≤ C * ‖system β a b u‖ := by
    refine closure_minimal (t := {u | ‖u‖ ≤ C * ‖system β a b u‖}) ?_
      (isClosed_le continuous_norm (by fun_prop)) (hD u)
    rintro - ⟨φ,hφ,rfl⟩
    change ‖_‖ ≤ C * ‖_‖
    refine (norm_le_partials _).trans ?_
    have h₁ := h.bound φ (φ.smooth ⊤) hφ
    have h₂ : ‖value₁ (Hs.ofSchwartz 1 φ)‖ = (eLpNorm φ 2 volume).toReal := by
      rw [value₁_schwartz,Lp.norm_def,eLpNorm_congr_ae (φ.coeFn_toLp 2 volume)]
    have h₃ (i : Fin 2) : ‖grad₁ i (Hs.ofSchwartz 1 φ)‖ =
        (eLpNorm (fun y => fderiv ℝ φ y (axis i)) 2 volume).toReal := by
      rw [grad₁_schwartz,Lp.norm_def,eLpNorm_congr_ae ((∂_{axis i} φ).coeFn_toLp 2 volume)]
      rfl
    have h₄ : ‖system β a b (Hs.ofSchwartz 1 φ)‖ = (eLpNorm (action β A B φ) 2 volume).toReal := by
      rw [Lp.norm_def,eLpNorm_congr_ae (system_test β a b φ),ha',hb']
    have h₅ : eLpNorm φ 2 volume ≠ ⊤ := (φ.memLp 2 volume).2.ne
    have h₆ (i : Fin 2) : eLpNorm (fun y => fderiv ℝ φ y (axis i)) 2 volume ≠ ⊤ :=
      ((∂_{axis i} φ).memLp 2 volume).2.ne
    have h₇ : eLpNorm (action β A B φ) 2 volume ≠ ⊤ := by
      rw [← ha',← hb',← eLpNorm_congr_ae (system_test β a b φ)]
      exact Lp.eLpNorm_ne_top _
    rw [h₂,Finset.sum_congr rfl fun i _ => h₃ i,h₄,← ENNReal.toReal_sum fun i _ => h₆ i,
      ← ENNReal.toReal_add h₅ (ENNReal.sum_ne_top.mpr fun i _ => h₆ i),
      ← ENNReal.toReal_ofReal hC,← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₇) h₁
  refine ⟨h₀,?_⟩
  have h₁ : AntilipschitzWith C.toNNReal (system β a b) :=
    (system β a b).antilipschitz_of_bound fun u => by rw [Real.coe_toNNReal C hC]; exact h₀ u
  have h₂ : IsClosed (range (system β a b)) :=
    h₁.isClosed_range (system β a b).uniformContinuous
  have h₃ : Dense (range (system β a b)) := by
    refine Metric.dense_iff.mpr fun g δ hδ => ?_
    obtain ⟨φ,hs,hc,hd⟩ := h.dense g (Lp.memLp g) (δ/2) (half_pos hδ)
    let ψ : 𝓢(X,W) := hc.toSchwartzMap hs
    refine ⟨system β a b (Hs.ofSchwartz 1 ψ),?_,mem_range_self _⟩
    rw [Metric.mem_ball,dist_eq_norm,Lp.norm_def]
    have h₄ : eLpNorm (system β a b (Hs.ofSchwartz 1 ψ) - g : L2Class 2 W) 2 volume ≤
        ENNReal.ofReal (δ/2) := by
      refine (eLpNorm_congr_ae ?_).trans_le hd
      filter_upwards [Lp.coeFn_sub (system β a b (Hs.ofSchwartz 1 ψ)) g,system_test β a b ψ]
        with y e₁ e₂
      rw [e₁,Pi.sub_apply,e₂,ha',hb']
      rfl
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₄).trans_lt ?_
    rw [ENNReal.toReal_ofReal (half_pos hδ).le]
    exact half_lt_self hδ
  exact range_eq_univ.mp (h₂.closure_eq ▸ h₃.closure_eq)

theorem value₁_norm (u : Hs 1 2 W) : ‖value₁ u‖ ≤ ‖u‖ := Hs.physical_norm_le zero_le_one u

/-- Solvability is stable under small perturbations. -/
theorem perturb_abstract {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (S K : E →L[ℝ] F) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ u, ‖u‖ ≤ C * ‖S u‖) (hs : Function.Surjective S)
    (hK : ∀ u, C * ‖K u‖ ≤ 1/2 * ‖u‖) :
    (∀ u, ‖u‖ ≤ 2 * C * ‖(S + K) u‖) ∧ Function.Surjective (S + K) := by
  refine ⟨fun u => ?_,fun g => ?_⟩
  · have h₁ : ‖S u‖ ≤ ‖(S + K) u‖ + ‖K u‖ := by
      refine (norm_sub_le ((S + K) u) (K u)).trans_eq' ?_
      rw [add_apply,add_sub_cancel_right]
    have h₂ := (hb u).trans (mul_le_mul_of_nonneg_left h₁ hC)
    rw [mul_add] at h₂
    linarith [hK u]
  · have hi : Function.Injective S := by
      refine (injective_iff_map_eq_zero S).mpr fun u hu => ?_
      have h₁ := hb u
      rw [hu,norm_zero,mul_zero] at h₁
      exact norm_le_zero_iff.mp h₁
    let e := ContinuousLinearEquiv.ofBijective S (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hs)
    have hes (v : F) : S (e.symm v) = v := e.apply_symm_apply v
    let T : E →L[ℝ] E := -(e.symm.toContinuousLinearMap.comp K)
    have hT : ‖T‖ < 1 := by
      refine (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0:ℝ) ≤ 1/2)
        fun u => ?_).trans_lt (by norm_num)
      change ‖-(e.symm (K u))‖ ≤ _
      rw [norm_neg]
      exact ((hb _).trans_eq (by rw [hes])).trans (hK u)
    obtain ⟨u,hu⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp
      (isUnit_one_sub_of_norm_lt_one hT)).2 (e.symm g)
    refine ⟨u,?_⟩
    have h₁ : u + e.symm (K u) = e.symm g := by
      rw [← hu]
      change _ = u - -(e.symm (K u))
      rw [sub_neg_eq_add]
    rw [add_apply]
    calc _ = S (u + e.symm (K u)) := by rw [map_add,hes]
      _ = g := by rw [h₁,hes]

/-- Solvability is stable under small changes of the zero order term. -/
theorem Solvable.perturb {a : Fin 2 → X →ᵇ U₀} {b b' : X →ᵇ U₀} {C : ℝ} (h : Solvable β a b C)
    (hC : 0 ≤ C) (hs : C * (‖β‖ * ‖b' - b‖) ≤ 1/2) : Solvable β a b' (2*C) := by
  let K : Hs 1 2 W →L[ℝ] L2Class 2 W := (times β (b' - b)).comp (value₁.restrictScalars ℝ)
  have hK (u : Hs 1 2 W) : ‖K u‖ ≤ ‖β‖ * ‖b' - b‖ * ‖u‖ :=
    ((times β).le_of_opNorm₂_le_of_le (times_norm β) le_rfl (value₁_norm u))
  have hd (u : Hs 1 2 W) : K u = times β b' (value₁ u) - times β b (value₁ u) :=
    congrArg (fun L : L2Class 2 W →L[ℝ] L2Class 2 W => L (value₁ u)) (map_sub (times β) b' b)
  have he : system β a b' = system β a b + K := by
    refine ContinuousLinearMap.ext fun u => ?_
    rw [add_apply,system_apply,system_apply,hd,add_add_sub_cancel]
  have hb (u : Hs 1 2 W) : C * ‖K u‖ ≤ 1/2 * ‖u‖ := by
    refine (mul_le_mul_of_nonneg_left (hK u) hC).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg u)
  have h₁ := perturb_abstract (system β a b) K hC h.bound h.onto hb
  rw [← he] at h₁
  exact ⟨h₁.1,h₁.2⟩

end Curvature.Optical.MassiveShear.Differentiation
