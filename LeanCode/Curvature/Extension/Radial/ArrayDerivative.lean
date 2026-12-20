import Curvature.Extension.Radial.ArrayEntries

/-!
# Weak derivatives and norm estimates for finite arrays

Real coordinates expand both the linear maps and their arguments. Taking
finite sums of the scalar weak identities recovers the array-valued
identity. The argument includes the zero-dimensional input or output.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Radial

open Sobolev
open Curvature.Extension.Classical (p)
open Curvature.Weighted (derivative derivative_spec derivative_unique)

namespace Entries

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def combined (C : Index E F → ℝ) : ℝ :=
  ∑ i : Index E F, ‖output i‖ * (C i * ‖input i‖)

theorem combined_nonneg {C : Index E F → ℝ} (hC : ∀ i, 0 ≤ C i) :
    0 ≤ combined C :=
  Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _)
    (mul_nonneg (hC i) (norm_nonneg _))

theorem combined_bound {C : Index E F → ℝ} {g : Index E F → X → ℂ} {f : X → E}
    (hC : ∀ i, 0 ≤ C i) (hm : ∀ i, AEStronglyMeasurable (g i) volume)
    (h : ∀ i, eLpNorm (g i) 2 volume ≤ ENNReal.ofReal (C i) * eLpNorm (input i ∘ f) 2 volume) :
    eLpNorm (fun x => ∑ i : Index E F, output i (g i x)) 2 volume ≤
      ENNReal.ofReal (combined C) * eLpNorm f 2 volume := by
  let G := fun i => output i ∘ g i
  have he : (fun x => ∑ i : Index E F, output i (g i x)) = ∑ i, G i := by
    funext x
    simp only [Finset.sum_apply, G, Function.comp_apply]
  rw [he, combined, ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (hC i) (norm_nonneg _))), Finset.sum_mul]
  refine le_trans (eLpNorm_sum_le (fun i _ =>
    (output i).continuous.comp_aestronglyMeasurable (hm i)) (by norm_num)) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (hC i), mul_assoc,
    mul_assoc]
  have hi : eLpNorm (input i ∘ f) 2 volume ≤ ENNReal.ofReal ‖input i‖ * eLpNorm f 2 volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => (input i).le_opNorm (f x)) _
  have ho : eLpNorm (G i) 2 volume ≤ ENNReal.ofReal ‖output i‖ * eLpNorm (g i) 2 volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => (output i).le_opNorm (g i x)) _
  exact ho.trans (mul_le_mul_right ((h i).trans (mul_le_mul_right hi _)) _)

omit [FiniteDimensional ℝ F] in
theorem projected_mem {f : X → E} (hf : MemLp (fun x => p x • f x) 2)
    (i : Index E F) : MemLp (fun x => p x • (input i ∘ f) x) 2 := by
  simpa only [Function.comp_def, map_smul] using hf.continuousLinearMap_comp (input i)

end Entries

def derivativeWeight (d : ℕ) (γ : MultiIndex 3) (x : X) :=
  p x ^ (1 - (d : ℝ) + (∑ j, γ j : ℕ))

variable {𝕂 : Type*} [RCLike 𝕂] {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕂 E] [NormedSpace 𝕂 F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕂 E] [IsScalarTower ℝ 𝕂 F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

open Entries

theorem array_derivative {d : ℕ} {K : X → E →L[𝕂] F}
    (hd : d=1 ∨ d=2) (hK : Homogeneous ((d : ℤ)-3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f : X → E}, MemLp (fun x => p x • f x) 2 →
      (∀ᵐ x, Integrable (fun y => K (x-y) (f y))) ∧
      ∀ γ : MultiIndex 3, (∑ j, γ j) ≤ d →
        let g := derivative ⊤ γ (arrayConvolve K f)
        HasWeakPartial ⊤ γ (arrayConvolve K f) g ∧
        MemLp (fun x => derivativeWeight d γ x • g x) 2 ∧
        eLpNorm (fun x => derivativeWeight d γ x • g x) 2 volume ≤
          ENNReal.ofReal B * eLpNorm (fun x => p x • f x) 2 volume ∧
        ((∑ j, γ j) < d → (∀ᵐ x, Integrable (fun y => lowerKernel γ K (x-y) (f y))) ∧
          g =ᵐ[volume] arrayConvolve (lowerKernel γ K) f) ∧
        ((∑ j, γ j) = d → eLpNorm g 2 volume ≤ ENNReal.ofReal B * eLpNorm f 2 volume) := by
  choose C hC h using fun i : Index E F => show ∃ _, _ from scalar_gain hd hK h0 hc i
  refine ⟨combined C, combined_nonneg hC, fun {f} hf => ?_⟩
  have hh (i : Index E F) := h i (projected_mem hf i)
  obtain ⟨hi,he⟩ := convolve_sum (fun i => (hh i).1)
  refine ⟨hi, fun γ hγ => ?_⟩
  choose g hw hm hb hl ht using fun i => (hh i).2 γ hγ
  let G := fun x => ∑ i : Index E F, output i (g i x)
  have hw' : HasWeakPartial ⊤ γ (arrayConvolve K f) G := by
    refine HasWeakDeriv.congr ?_ (ae_restrict_of_ae he.symm) EventuallyEq.rfl
    exact HasWeakDeriv.finset_sum Finset.univ fun i _ =>
      HasWeakDeriv.postcomp (hw i) (output i)
  have hu : derivative ⊤ γ (arrayConvolve K f) =ᵐ[volume] G := by
    simpa only [Weighted.vol, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using!
      derivative_unique hw'
  let W := derivativeWeight d γ
  let Y := fun i x => W x • g i x
  have hu' : (fun x => W x • derivative ⊤ γ (arrayConvolve K f) x) =ᵐ[volume]
      (fun x => ∑ i : Index E F, output i (Y i x)) := by
    filter_upwards [hu] with x hx
    simp only [hx, G, Finset.smul_sum, Y, map_smul]
  refine ⟨derivative_spec hw', ?_, ?_, ?_, ?_⟩
  · exact (memLp_congr_ae hu').mpr
      (memLp_finsetSum _ fun i _ => (hm i).continuousLinearMap_comp (output i))
  · rw [eLpNorm_congr_ae hu']
    refine combined_bound (g := Y) hC (fun i => (hm i).1) (fun i => ?_)
    simpa only [Function.comp_def, map_smul] using! hb i
  · intro hlt
    have H (i : Index E F) := hl i hlt
    simp_rw [lowerKernel_comp hc] at H
    obtain ⟨hi',he'⟩ := convolve_sum (fun i => (H i).1)
    refine ⟨hi', hu.trans (EventuallyEq.trans ?_ he'.symm)⟩
    filter_upwards [ae_all_iff.mpr fun i => (H i).2] with x hx
    exact Finset.sum_congr rfl fun i _ => congrArg (output i) (hx i)
  · intro heq
    have hgm (i) : AEStronglyMeasurable (g i) volume := by
      simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using!
        (HasWeakDeriv.target (hw i)).aestronglyMeasurable
    rw [eLpNorm_congr_ae hu]
    exact combined_bound hC hgm (fun i => ht i heq)

end Curvature.Extension.Radial
