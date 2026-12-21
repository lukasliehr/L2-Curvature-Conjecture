import Curvature.Sharp.Interpolation.Lists

/-!
# List norms and physical ranges on the plane

For `sc:sharp:interpolation` (a), the list result is stated
for arbitrary finite index types. The norm in the finite
domain is inherited from the list of Sobolev classes, scaled
by the square root of the common normalization.
-/

open Filter MeasureTheory FourierTransform Set
open scoped ENNReal NNReal Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Sharp.Interpolation
open Sobolev (L2Class Hs Complexified embedL2)
open Curvature.Interpolation (Pair c c_pos)

variable {r s : ℝ} {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]

theorem complex_attained (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : Attained (complexPair E) := by
  intro r hr f
  obtain ⟨v,hv⟩ := minimizer hr f
  exact ⟨_,v,sub_add_cancel _ _,(complex_K hr f).trans (cost_exact hv).symm⟩

theorem real_attained (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Attained (realPair E) := by
  intro r hr f
  obtain ⟨v,hv⟩ := real_minimizer hr f
  exact ⟨_,v,sub_add_cancel _ _,(real_K hr f).trans ((real_cost r f v).trans (cost_exact hv)).symm⟩

theorem finite_square {a : ℝ≥0∞} : a ^ 2 < ⊤ ↔ a < ⊤ := by simp [ENNReal.pow_lt_top_iff]

section
variable {𝕜 : Type*} [RCLike 𝕜] {G F : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {P : Pair 𝕜 G E F} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (h : Attained P)
include h

theorem Attained.finite_iff (s : ℝ) (z : Array ι G) :
    z ∈ (lists ι P).finite s ↔ ∀ i, P.size s (z i) < ⊤ := by
  rw [Pair.mem_finite,and_iff_right (h.lists_total z),← finite_square,h.size_sq,ENNReal.sum_lt_top]
  simp only [Finset.mem_univ,true_implies,finite_square]

theorem Attained.range (s : ℝ) (j : Y →ₗ[𝕜] G)
    (he : ∀ z, P.size s z < ⊤ ↔ z ∈ Set.range j) :
    (lists ι P).finite s = LinearMap.range (rows ι j) := by
  ext z
  rw [h.finite_iff]
  simp_rw [he]
  constructor
  · intro hz
    choose y hy using hz
    exact ⟨WithLp.toLp 2 y,PiLp.ext fun i => hy i⟩
  rintro ⟨y,rfl⟩ i
  exact ⟨y i,rfl⟩

theorem Attained.size_eq {a : ℝ≥0∞} (s : ℝ) (j : Y →ₗ[𝕜] G)
    (he : ∀ z, P.size s (j z) = a * ‖z‖ₑ) (z : Array ι Y) :
    (lists ι P).size s (rows ι j z) = a * ‖z‖ₑ := by
  apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).injective
  dsimp only
  rw [ENNReal.rpow_two,ENNReal.rpow_two,h.size_sq,mul_pow,← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _),PiLp.norm_sq_eq_of_L2,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change P.size s (j (z i)) ^ 2 = _
  rw [he,mul_pow,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

end

section Complex
variable [InnerProductSpace ℂ E] [CompleteSpace E]

theorem complex_lists_K (hr : 0 < r) (z : Array ι (L2Class 2 E)) :
    (lists ι (complexPair E)).K r z ^ 2 =
      ∑ i, ∫ ξ, density r (𝓕 (z i) : L2Class 2 E) ξ := by
  rw [(complex_attained E).K_sq hr]
  exact Finset.sum_congr rfl fun i _ => complex_K hr (z i)

theorem complex_lists_sq (hs : s ∈ Ioo (0:ℝ) 1) (z : Array ι (L2Class 2 E)) :
    (lists ι (complexPair E)).size s z ^ 2 =
      ENNReal.ofReal (c s) * ∑ i, hSize s (𝓕 (z i) : L2Class 2 E) ^ 2 := by
  rw [(complex_attained E).size_sq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => complex_size_sq hs (z i)

theorem complex_lists_range (hs : s ∈ Ioo (0:ℝ) 1) :
    (lists ι (complexPair E)).finite s =
      LinearMap.range (rows ι (Hs.physical hs.1.le).toLinearMap) :=
  (complex_attained E).range s _ (complex_finite_iff hs)

theorem complex_lists_eq (hs : s ∈ Ioo (0:ℝ) 1) (v : Array ι (Hs s 2 E)) :
    (lists ι (complexPair E)).size s (rows ι (Hs.physical hs.1.le).toLinearMap v) =
      ENNReal.ofReal (√(c s)) * ‖v‖ₑ :=
  (complex_attained E).size_eq s _ (complex_eq hs) v

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem real_lists_K (hr : 0 < r) (z : Array ι (L2Class 2 E)) :
    (lists ι (realPair E)).K r z ^ 2 =
      ∑ i, ∫ ξ, density r (𝓕 (embedL2 (z i)) : L2Class 2 (Complexified E)) ξ := by
  rw [(real_attained E).K_sq hr]
  exact Finset.sum_congr rfl fun i _ => real_K hr (z i)

theorem real_lists_sq (hs : s ∈ Ioo (0:ℝ) 1) (z : Array ι (L2Class 2 E)) :
    (lists ι (realPair E)).size s z ^ 2 =
      ENNReal.ofReal (c s) *
        ∑ i, hSize s (𝓕 (embedL2 (z i)) : L2Class 2 (Complexified E)) ^ 2 := by
  rw [(real_attained E).size_sq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => real_size_sq hs (z i)

theorem real_lists_range (hs : s ∈ Ioo (0:ℝ) 1) :
    (lists ι (realPair E)).finite s =
      LinearMap.range (rows ι (Hs.realPhysical hs.1.le).toLinearMap) :=
  (real_attained E).range s _ (real_finite_iff hs)

theorem real_lists_eq (hs : s ∈ Ioo (0:ℝ) 1) (v : Array ι (Hs.realSpace s 2 E)) :
    (lists ι (realPair E)).size s (rows ι (Hs.realPhysical hs.1.le).toLinearMap v) =
      ENNReal.ofReal (√(c s)) * ‖v‖ₑ :=
  (real_attained E).size_eq s _ (real_eq hs) v

end Real
end Curvature.Sharp.Interpolation
