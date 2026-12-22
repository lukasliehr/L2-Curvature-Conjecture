import Curvature.Geometry.EuclideanComparison
import Curvature.Harmonic.CompactBalls
import Curvature.Optical.Buffer.Charts

/-!
# Distance and optical chart comparison on a buffer

For `st:fd093-1:buffer-distance`. The slices of a buffer are complete and their distances are
comparable to the Euclidean distance. The optical maps and their inverses are Lipschitz with
constant `a = A√Λ`, by the differential bounds and the mean value theorem on ℝ³.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

/-- A map with a global bound on its differential is Lipschitz. -/
theorem norm_sub_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : V → W} {C : ℝ} (hf : Differentiable ℝ f) (hC : 0 ≤ C)
    (h : ∀ x v, ‖fderiv ℝ f x v‖ ≤ C * ‖v‖) (x y : V) : ‖f x - f y‖ ≤ C * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf z)
    (fun z _ => ContinuousLinearMap.opNorm_le_bound _ hC (h z)) (mem_univ y) (mem_univ x)

/-- The differentials of a diffeomorphism and of its inverse are inverse to each other. -/
theorem fderiv_symm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (e : V ≃ₘ[ℝ] W) (z v : W) :
    fderiv ℝ e (e.symm z) (fderiv ℝ e.symm z v) = v := by
  have hd : Differentiable ℝ e := e.contMDiff.contDiff.differentiable (by simp)
  have hi : Differentiable ℝ e.symm := e.symm.contMDiff.contDiff.differentiable (by simp)
  have hc := (hd (e.symm z)).hasFDerivAt.comp z (hi z).hasFDerivAt
  have hid : (e ∘ e.symm : W → W) = id := funext e.apply_symm_apply
  rw [hid] at hc
  exact congrArg (fun L : W →L[ℝ] W => L v) (hc.unique (hasFDerivAt_id z))

namespace BufferSlab

open Angular (Space Sphere ChartPlane planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open NormalData (Ψ)

variable {S Λ A : ℝ} (B : BufferSlab S Λ) {t : ℝ}

/-- The metric of a slice of the buffer. -/
theorem riemannian (ht : t ∈ Icc 0 S) : IsRiemannian 𝓘(ℝ,Space) (B.slab.h t) :=
  B.slab.riemannian t ht

section Lengths

variable (ht : t ∈ Icc 0 S)
include ht

theorem length_le (x v : Space) : B.slab.length (t,x) v ≤ √Λ * ‖v‖ := by
  refine (Real.sqrt_le_sqrt (B.upper t ht x v)).trans_eq ?_
  rw [Real.sqrt_mul B.Λ_pos.le,Real.sqrt_sq (norm_nonneg v)]

theorem norm_le_length (x v : Space) : ‖v‖ ≤ √Λ * B.slab.length (t,x) v := by
  have h : ‖v‖^2 ≤ Λ * B.slab.slice (t,x) v v := by
    have h := mul_le_mul_of_nonneg_left (B.lower t ht x v) B.Λ_pos.le
    rwa [← mul_assoc,mul_inv_cancel₀ B.Λ_pos.ne',one_mul] at h
  refine (Real.le_sqrt (norm_nonneg v) ((sq_nonneg _).trans h) |>.mpr h).trans_eq ?_
  exact Real.sqrt_mul B.Λ_pos.le _

/-- The slice distance is comparable to the Euclidean distance. -/
theorem dist_comparison (x x' : Space) :
    (√Λ)⁻¹ * ‖x - x'‖ ≤ (B.riemannian ht).dist x x' ∧
      (B.riemannian ht).dist x x' ≤ √Λ * ‖x - x'‖ := by
  have h := ((B.riemannian ht).metric_comparison (inv_pos.mpr B.Λ_pos)
    ((inv_le_one_of_one_le₀ B.one_le_Λ).trans B.one_le_Λ)
    fun y w => ⟨B.lower t ht y w,B.upper t ht y w⟩).1 x x'
  rwa [Real.sqrt_inv] at h

/-- The slices are complete for the slice distance. -/
theorem complete : (B.riemannian ht).LengthComplete ∧ (B.riemannian ht).SequentiallyComplete ∧
    @CompleteSpace Space (B.riemannian ht).metric.toUniformSpace := by
  have h := ((B.riemannian ht).metric_comparison (inv_pos.mpr B.Λ_pos)
    ((inv_le_one_of_one_le₀ B.one_le_Λ).trans B.one_le_Λ)
    fun y w => ⟨B.lower t ht y w,B.upper t ht y w⟩).2
  refine ⟨fun u hu => ?_,h⟩
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  have hs : 0 < √Λ := Real.sqrt_pos.mpr B.Λ_pos
  obtain ⟨n,hn⟩ := hu ((√Λ)⁻¹ * ε) (by positivity)
  refine ⟨n,fun m hm k hk => ?_⟩
  have h1 := (B.dist_comparison ht (u m) (u k)).1
  have h2 : (B.riemannian ht).dist (u m) (u k) < (√Λ)⁻¹ * ε :=
    (ENNReal.lt_ofReal_iff_toReal_lt (hn m hm k hk).ne_top).mp (hn m hm k hk)
  rw [dist_eq_norm]
  exact lt_of_mul_lt_mul_left (h1.trans_lt h2) (inv_pos.mpr hs).le

end Lengths

namespace Charts

variable {B} (h : B.Charts A) (ht : t ∈ Icc 0 S) (θ : Sphere)
include h ht

/-- The optical map is `A√Λ`-Lipschitz. -/
theorem lipschitz (x x' : Space) :
    ‖Ψ B.u t θ x - Ψ B.u t θ x'‖ ≤ A * √Λ * ‖x - x'‖ := by
  obtain ⟨e,he⟩ := h.diffeo t ht θ
  have hf : ⇑e = Ψ B.u t θ := funext he
  have hd : Differentiable ℝ (Ψ B.u t θ) :=
    hf ▸ e.contMDiff.contDiff.differentiable (by simp)
  refine norm_sub_le (W := PhaseSpace θ) (f := Ψ B.u t θ) hd (mul_nonneg (zero_le_one.trans h.one_le) (Real.sqrt_nonneg _))
    (fun y v => ?_) x x'
  refine (h.forward t ht θ y v).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (B.length_le ht y v) (zero_le_one.trans h.one_le)

/-- The inverse optical map is `A√Λ`-Lipschitz. -/
theorem inverse_lipschitz (y y' : PhaseSpace θ) :
    ‖B.X θ (t,y) - B.X θ (t,y')‖ ≤ A * √Λ * ‖y - y'‖ := by
  obtain ⟨e,he,hX⟩ := h.diffeo_symm θ ht
  have hf : ⇑e = Ψ B.u t θ := funext he
  have hi : Differentiable ℝ e.symm := e.symm.contMDiff.contDiff.differentiable (by simp)
  rw [← hX,← hX]
  refine norm_sub_le (V := PhaseSpace θ) (W := Space) (f := e.symm) hi (mul_nonneg (zero_le_one.trans h.one_le) (Real.sqrt_nonneg _))
    (fun z v => ?_) y y'
  have h1 := h.inverse t ht θ (e.symm z) (fderiv ℝ e.symm z v)
  rw [← hf,fderiv_symm e z v] at h1
  calc _ ≤ √Λ * B.slab.length (t,e.symm z) (fderiv ℝ e.symm z v) := B.norm_le_length ht _ _
    _ ≤ √Λ * (A * ‖v‖) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = A * √Λ * ‖v‖ := by ring

/-- The open unit neighbourhood of the image of a ball lies in the ball of radius `ar+1`. -/
theorem neighbourhood {r : ℝ} {x : Space} (hx : ‖x‖ ≤ r) {z : PhaseSpace θ}
    (hz : ‖z - Ψ B.u t θ x‖ < 1) : ‖z - Ψ B.u t θ 0‖ < A * √Λ * r + 1 := by
  have h1 := h.lipschitz ht θ x 0
  rw [sub_zero] at h1
  have h2 : A * √Λ * ‖x‖ ≤ A * √Λ * r := mul_le_mul_of_nonneg_left hx
    (mul_nonneg (zero_le_one.trans h.one_le) (Real.sqrt_nonneg _))
  linarith [norm_sub_le_norm_sub_add_norm_sub z (Ψ B.u t θ x) (Ψ B.u t θ 0)]

/-- The preimage of the ball of radius `R` about `Ψ(0)` lies in the ball of radius `aR`. -/
theorem preimage {R : ℝ} {x : Space} (hx : ‖Ψ B.u t θ x - Ψ B.u t θ 0‖ < R) :
    ‖x‖ < A * √Λ * R := by
  have h1 := h.inverse_lipschitz ht θ (Ψ B.u t θ x) (Ψ B.u t θ 0)
  rw [h.left θ ht,h.left θ ht,sub_zero] at h1
  exact h1.trans_lt (mul_lt_mul_of_pos_left hx
    (mul_pos (zero_lt_one.trans_le h.one_le) (Real.sqrt_pos.mpr B.Λ_pos)))

end Charts
end BufferSlab
end Curvature.Optical.Buffer
