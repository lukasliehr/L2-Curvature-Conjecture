import Curvature.Sharp.Kernels.Representative

/-!
# Vector-valued symbols on the plane

A single square-sum estimate gives the sharp L² multiplier
bound, without replacing the vector by two independent bounds.
Both inverse divergence and the gradient use this construction.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class Gradient Hs axis classicalGradient kernel)
variable {N j : ℕ} {E : Type*} [NormedAddCommGroup E]

namespace Kernels

structure VectorSymbol (N j : ℕ) (C : ℝ) where
  value : X → Fin 2 → ℂ
  measurable : ∀ i, Measurable fun ξ => value ξ i
  outside : ∀ ξ ∉ band N j, ∀ i, value ξ i = 0
  nonnegative : 0 ≤ C
  bound : ∀ ξ, ∑ i, ‖value ξ i‖ ^ 2 ≤ C^2

namespace VectorSymbol

variable {C : ℝ} (B : VectorSymbol N j C) [InnerProductSpace ℂ E]

def product (ξ : X) (x : E) : Gradient 2 E := WithLp.toLp 2 fun i => B.value ξ i • x

theorem norm_product (ξ : X) (x : E) : ‖B.product ξ x‖ ≤ C * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg B.nonnegative (norm_nonneg _))).mp
  rw [Sobolev.gradient_norm_sq,mul_pow]
  simpa only [product,PiLp.toLp_apply,norm_smul,mul_pow,Finset.sum_mul] using
    mul_le_mul_of_nonneg_right (B.bound ξ) (sq_nonneg ‖x‖)

theorem mem (v : L2Class 2 E) : MemLp (fun ξ => B.product ξ (v ξ)) 2 := by
  apply memLp_piLp_iff.mpr
  intro i
  refine ((Lp.memLp v).const_smul C).mono
    ((B.measurable i).aestronglyMeasurable.smul (Lp.memLp v).1) ?_
  filter_upwards with ξ
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg B.nonnegative]
  exact (PiLp.norm_apply_le (B.product ξ (v ξ)) i).trans (B.norm_product _ _)

def raw : L2Class 2 E →ₗ[ℂ] L2Class 2 (Gradient 2 E) where
  toFun v := (B.mem v).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(B.mem (u+v)).coeFn_toLp,Lp.coeFn_add u v,
      Lp.coeFn_add ((B.mem u).toLp _) ((B.mem v).toLp _),(B.mem u).coeFn_toLp,
      (B.mem v).coeFn_toLp] with ξ h hu he ha hb
    rw [h,he,Pi.add_apply,ha,hb,hu,Pi.add_apply]
    exact PiLp.ext fun i => smul_add (B.value ξ i) _ _
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [(B.mem (c • v)).coeFn_toLp,Lp.coeFn_smul c v,
      Lp.coeFn_smul c ((B.mem v).toLp _),(B.mem v).coeFn_toLp] with ξ h hv he ha
    rw [h,hv,RingHom.id_apply,he,Pi.smul_apply,Pi.smul_apply,ha]
    exact PiLp.ext fun i => smul_comm (B.value ξ i) c _

theorem raw_bound (v : L2Class 2 E) : ‖B.raw v‖ ≤ C * ‖v‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(B.mem v).coeFn_toLp] with ξ he
  exact (congrArg norm he).trans_le (B.norm_product ξ (v ξ))

variable [CompleteSpace E]

def operator : L2Class 2 E →L[ℂ] L2Class 2 (Gradient 2 E) :=
  (Lp.fourierTransformₗᵢ X (Gradient 2 E)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (B.raw.mkContinuous C B.raw_bound) ∘L
    (Lp.fourierTransformₗᵢ X E).toContinuousLinearEquiv.toContinuousLinearMap

theorem operator_fourier (u : L2Class 2 E) :
    (𝓕 (B.operator u) : L2Class 2 (Gradient 2 E)) = B.raw (𝓕 u) :=
  fourier_fourierInv_eq _

theorem frequency (u : L2Class 2 E) :
    (𝓕 (B.operator u) : L2Class 2 (Gradient 2 E)) =ᵐ[volume]
      fun ξ => B.product ξ ((𝓕 u : L2Class 2 E) ξ) := by
  rw [B.operator_fourier]
  exact (B.mem (𝓕 u : L2Class 2 E)).coeFn_toLp

theorem norm_operator : ‖(B.operator (E := E))‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ B.nonnegative
  intro u
  rw [← Lp.norm_fourier_eq (B.operator u),B.operator_fourier]
  exact (B.raw_bound _).trans_eq (congrArg (C * ·) (Lp.norm_fourier_eq u))

theorem localized (u : L2Class 2 E) : Localized N j (B.operator u) := by
  filter_upwards [B.frequency u] with ξ h
  intro hξ
  rw [h]
  exact PiLp.ext fun i => by simp [product,B.outside ξ hξ i]

theorem integral (u : L2Class 2 E) (x : X) (i : Fin 2) :
    rep (B.operator u) x i =
      ∫ ξ, kernel (2*π) ξ x • B.value ξ i • (𝓕 u : L2Class 2 E) ξ := by
  let L := PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin 2 => E) i
  rw [rep_integral]
  change L (∫ ξ, kernel (2*π) ξ x • (𝓕 (B.operator u) : L2Class 2 (Gradient 2 E)) ξ) = _
  rw [← L.integral_comp_comm (Sobolev.integrable_kernel_smul (B.localized u).integrable _ _)]
  refine integral_congr_ae ?_
  filter_upwards [B.frequency u] with ξ h
  rw [h,map_smul]
  rfl

end VectorSymbol
end Kernels
end Curvature.Sharp
