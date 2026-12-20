import Curvature.Sobolev.Ball.Norms
import Curvature.Sobolev.RealEmbedding
import Curvature.Sobolev.Interpolation

/-!
# Sharp low-order comparison in the direction needed on balls

For `st:fourier:ball-sobolev`, compare both norms to one sum over
multi-indices. At order zero and one all multiplicities are one.
At order two the upper coefficient is at most 2, which suffices for
the displayed constant.
-/

open Filter MeasureTheory Metric Set Finset TopologicalSpace
open scoped ENNReal

noncomputable section

namespace Curvature.Sobolev.Ball

open Curvature.Extension.Ball.Density
open Curvature.Extension.Classical (Word toIndex wordCount wordCount_pos wordCount_le)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} {f : X → E} {G : X → Gradient 3 E} {T : X → Hessian 3 E}

private theorem sum_word_eq (A : MultiIndex 3 → ℝ) :
    ∑ σ : Word m, A (toIndex σ).val =
      ∑ α : Weighted.JetIndex m, (wordCount α : ℝ) * A α.val := by
  rw [← sum_fiberwise univ toIndex]
  refine sum_congr rfl fun α _ => ?_
  unfold wordCount
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun σ hσ => congrArg (fun β : Weighted.JetIndex m => A β.val)
    (mem_filter.mp hσ).2

theorem whole (h : OrderedData ⊤ m 2 f G T) (hm : m ≤ 2) :
    ∃ u : Hs.realSpace (m:ℝ) 3 E,
      ⇑(Hs.realPhysical (Nat.cast_nonneg m) u) =ᵐ[volume] f ∧
      Q ⊤ m f G T ^ 2 ≤ m.factorial * ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ m.factorial * Q ⊤ m f G T ^ 2 := by
  classical
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨U,hU⟩ := h.cartesian hm (by norm_num)
  have he : volume.restrict ((⊤ : Region) : Set X) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hL (α : MultiIndex 3) (ha : α ∈ indices 3 m) : MemLp (U α) 2 := he ▸ (hU α ha).2
  have hf : MemLp f 2 := he ▸ h.value
  let V := fun α : MultiIndex 3 => if ha : α ∈ indices 3 m then (hL α ha).toLp _ else 0
  have hv (α : MultiIndex 3) (ha : α ∈ indices 3 m) :
      HasWeakPartial ⊤ α (hf.toLp f) (V α) := by
    rw [show V α = _ from dif_pos ha]
    exact HasWeakDeriv.congr (hU α ha).1 (ae_restrict_of_ae hf.coeFn_toLp.symm)
      (ae_restrict_of_ae (hL α ha).coeFn_toLp.symm)
  obtain ⟨u,hu⟩ := (Hs.mem_real_integer_iff m (hf.toLp f)).mpr
    (fun α ha => ⟨V α, hv α ha⟩)
  have hn := Hs.real_integer_norm_sq (u := u) (g := V) (fun α ha => by rw [hu]; exact hv α ha)
  have ha (α : Weighted.JetIndex m) : ‖V α.val‖ = size ⊤ (U α.val) := by
    rw [show V α.val = (hL _ α.property).toLp _ from dif_pos α.property, Lp.norm_toLp, size, he]
  rw [← sum_coe_sort (indices 3 m)] at hn
  have hw := Q_words h hU hm
  rw [sum_word_eq (fun α => size ⊤ (U α) ^ 2)] at hw
  have hcoeff (α : Weighted.JetIndex m) : coefficient m α.val ≤ m.factorial := by
    rw [coefficient_factorial α.property]
    exact Nat.div_le_self _ _
  refine ⟨u, by rw [hu]; exact hf.coeFn_toLp, ?_⟩
  rw [hw, hn, mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun α _ => ?_
    rw [ha α, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact le_trans (by exact_mod_cast wordCount_le α : (wordCount α : ℝ) ≤ m.factorial)
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast coefficient_pos m α.val))
  · refine sum_le_sum fun α _ => ?_
    rw [ha α, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact le_trans (by exact_mod_cast hcoeff α : (coefficient m α.val : ℝ) ≤ m.factorial)
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast wordCount_pos α))

theorem class_low (h : OrderedData ⊤ m 2 f G T) (hm : m ≤ 1) :
    ∃ u : Hs.realSpace (m:ℝ) 3 E,
      ⇑(Hs.realPhysical (Nat.cast_nonneg m) u) =ᵐ[volume] f ∧ ‖u‖ = Q ⊤ m f G T := by
  obtain ⟨u,hu,h₁,h₂⟩ := whole h (hm.trans (by decide))
  have he : m.factorial = 1 := by interval_cases m <;> rfl
  rw [he, Nat.cast_one, one_mul] at h₁ h₂
  exact ⟨u,hu,le_antisymm (le_of_sq_le_sq h₂ (Real.sqrt_nonneg _))
    (le_of_sq_le_sq h₁ (norm_nonneg _))⟩

theorem class_two (h : OrderedData ⊤ 2 2 f G T) :
    ∃ u : Hs.realSpace 2 3 E, ⇑(Hs.realPhysical (by norm_num) u) =ᵐ[volume] f ∧
      ‖u‖ ≤ Real.sqrt 2 * Q ⊤ 2 f G T := by
  obtain ⟨u,hu,_,he⟩ := whole h le_rfl
  have he' : ‖u‖ ≤ Real.sqrt 2 * Q ⊤ 2 f G T := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    simpa [Nat.factorial] using he
  exact ⟨u,hu,he'⟩

end Curvature.Sobolev.Ball
