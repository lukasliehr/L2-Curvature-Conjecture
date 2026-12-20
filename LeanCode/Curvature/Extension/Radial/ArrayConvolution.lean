import Curvature.Extension.Radial.ArrayDerivative

/-!
# Weighted gain for finite-dimensional homogeneous convolutions

Part 5, `sc:ce-radial:first-order`. The bound sums the L² norms of
the individual weak derivatives. It covers finite-dimensional real
or complex Euclidean spaces and, more generally, any compatible
finite-dimensional normed spaces over these fields.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Radial

open Sobolev
open Curvature.Extension.Classical (p p_pos p_continuous)
open Curvature.Weighted (derivative)

section Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}

theorem p_translate (x h : X) : p x ≤ (1 + ‖h‖) * p (x+h) := by
  have hh := norm_sub_le (x+h) h
  rw [add_sub_cancel_right] at hh
  unfold p
  nlinarith [mul_nonneg (norm_nonneg h) (norm_nonneg (x+h))]

theorem weighted_translate (hf : MemLp (fun x => p x • f x) 2) (h : X) :
    MemLp (fun x => p x • f (x+h)) 2 := by
  have he : AEStronglyMeasurable f volume := by
    refine ((p_continuous.inv₀ (fun x => (p_pos x).ne')).aestronglyMeasurable.smul hf.1).congr ?_
    exact .of_forall fun x => inv_smul_smul₀ (p_pos x).ne' _
  have hm := measurePreserving_add_right volume h
  refine (hf.comp_measurePreserving hm).of_le_mul (c := 1 + ‖h‖)
    (p_continuous.aestronglyMeasurable.smul (he.comp_measurePreserving hm)) ?_
  filter_upwards with x
  simp only [Function.comp_apply, norm_smul, Real.norm_of_nonneg (p_pos _).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (p_translate x h) (norm_nonneg _)

end Translation

section Representatives

variable {𝕂 : Type*} [RCLike 𝕂] {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕂 E] [NormedSpace 𝕂 F]
    [NormedSpace ℝ F] {f g : X → E}

theorem arrayConvolve_congr (K : X → E →L[𝕂] F) (h : f =ᵐ[volume] g) :
    arrayConvolve K f = arrayConvolve K g := by
  funext x
  exact integral_congr_ae (h.mono fun y hy => congrArg (K (x-y)) hy)

omit [NormedSpace ℝ F] in
theorem arrayConvolve_integrable_congr (K : X → E →L[𝕂] F) (h : f =ᵐ[volume] g) (x : X) :
    Integrable (fun y => K (x-y) (f y)) ↔ Integrable (fun y => K (x-y) (g y)) :=
  integrable_congr (h.mono fun y hy => congrArg (K (x-y)) hy)

theorem arrayConvolve_translate (K : X → E →L[𝕂] F) (f : X → E) (h x : X) :
    arrayConvolve K (fun y => f (y+h)) x = arrayConvolve K f (x+h) := by
  have he := integral_add_right_eq_self (μ := volume)
    (fun y => K (x+h-y) (f y)) h
  simpa only [arrayConvolve, add_sub_add_right_eq_sub] using he

end Representatives

variable {𝕂 : Type*} [RCLike 𝕂] {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕂 E] [NormedSpace 𝕂 F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕂 E] [IsScalarTower ℝ 𝕂 F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {d : ℕ} {K : X → E →L[𝕂] F}

theorem arrayConvolve_linear (hd : d=1 ∨ d=2) (hK : Homogeneous ((d : ℤ)-3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    {f g u : X → E} (hf : MemLp (fun x => p x • f x) 2)
    (hg : MemLp (fun x => p x • g x) 2) {a b : 𝕂}
    (hu : u =ᵐ[volume] a • f + b • g) :
    MemLp (fun x => p x • u x) 2 ∧
    arrayConvolve K u =ᵐ[volume] a • arrayConvolve K f + b • arrayConvolve K g := by
  obtain ⟨_,_,h⟩ := array_derivative hd hK h0 hc
  constructor
  · apply (memLp_congr_ae _).mpr ((hf.const_smul a).add (hg.const_smul b))
    filter_upwards [hu] with x hx
    simp only [hx, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (p x) a, smul_comm (p x) b]
  rw [arrayConvolve_congr K hu]
  filter_upwards [(h hf).1, (h hg).1] with x hx hy
  simp only [Pi.add_apply, Pi.smul_apply, arrayConvolve, map_add, map_smul]
  have hx' : Integrable (fun y => a • K (x-y) (f y)) := hx.smul a
  have hy' : Integrable (fun y => b • K (x-y) (g y)) := hy.smul b
  rw [integral_add hx' hy', integral_smul, integral_smul]

theorem array_weighted_convolution (hd : d=1 ∨ d=2) (hK : Homogeneous ((d : ℤ)-3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : X → E}, MemLp (fun x => p x • f x) 2 →
      let W := arrayConvolve K f
      (∀ᵐ x, Integrable (fun y => K (x-y) (f y))) ∧
      (∑ γ ∈ indices 3 d, eLpNorm (fun x =>
          derivativeWeight d γ x • derivative ⊤ γ W x) 2 volume) ≤
        ENNReal.ofReal C * eLpNorm (fun x => p x • f x) 2 volume ∧
      ∀ γ : MultiIndex 3, (∑ j, γ j) ≤ d →
        let g := derivative ⊤ γ W
        HasWeakPartial ⊤ γ W g ∧ MemLp (fun x => derivativeWeight d γ x • g x) 2 ∧
        ((∑ j, γ j) < d → (∀ᵐ x, Integrable (fun y => lowerKernel γ K (x-y) (f y))) ∧
          g =ᵐ[volume] arrayConvolve (lowerKernel γ K) f) ∧
        ((∑ j, γ j) = d → eLpNorm g 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume) := by
  obtain ⟨B,hB,h⟩ := array_derivative hd hK h0 hc
  let C := ∑ _ ∈ indices 3 d, B
  have hC : B ≤ C := Finset.single_le_sum (f := fun _ => B) (fun _ _ => hB)
    (show (0 : MultiIndex 3) ∈ indices 3 d by simp)
  refine ⟨C,hB.trans hC,fun {f} hf => ⟨(h hf).1, ?_, fun γ hγ => ?_⟩⟩
  · rw [show C = ∑ _ ∈ indices 3 d, B from rfl, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => hB), Finset.sum_mul]
    exact Finset.sum_le_sum fun γ hγ => ((h hf).2 γ (mem_indices.mp hγ)).2.2.1
  · obtain ⟨hw,hm,_,hl,ht⟩ := (h hf).2 γ hγ
    exact ⟨hw,hm,hl,fun he =>
      (ht he).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)⟩

end Curvature.Extension.Radial
