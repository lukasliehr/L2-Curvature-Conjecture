import Curvature.Analysis.MatrixEstimates
import Curvature.Extension.Classical.Norms

/-!
# Weighted and local Sobolev norms with the base 1 + |x|

Definition `st:nonlinear:weighted`. The sizes are the square sums over one representative of each
multi-index which are already used on the classical extension (`Extension.Classical.multiNorm`, with
the base `1 + ‖x‖`), for the local norm (`Weighted.unweightedNorm`) and with the smooth weight
(`Weighted.weightedNorm`). This file records their displayed integral formulas, the empty ball, the
length of one order of derivatives, and the Frobenius length of `g - e`.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.DatumNorms

open Weighted
open Extension.Classical (multiNorm multiSq termNorm term multiplier multiplier_pos)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {s : ℕ} {δ : ℝ} {u v : X → E}

/-- The exponent `-2δ - 3 + 2|α|` of the display. -/
theorem exponent_double (δ : ℝ) (α : Index) :
    exponent δ α + exponent δ α = -2 * δ - 3 + 2 * (degree α : ℝ) := by
  unfold exponent
  ring

theorem power_length {b : ℝ} (hb : 0 < b) (δ : ℝ) (α : Index) (e : E) :
    ‖b ^ exponent δ α • e‖ₑ ^ 2 =
      ENNReal.ofReal (b ^ (-2 * δ - 3 + 2 * (degree α : ℝ)) * ‖e‖ ^ 2) := by
  have h₀ : 0 ≤ b ^ exponent δ α := (Real.rpow_pos_of_pos hb _).le
  rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg h₀, ← ENNReal.ofReal_pow (by positivity),
    mul_pow, sq (b ^ exponent δ α), ← Real.rpow_add hb, exponent_double]

/-- The first displayed square, with the base `1 + |x|`. -/
theorem size_sq (Ω : Region) (s : ℕ) (δ : ℝ) (u : X → E) :
    multiNorm Ω s δ u ^ 2 = ∑ α : JetIndex s, ∫⁻ x in (Ω : Set X),
      ENNReal.ofReal ((1 + ‖x‖) ^ (-2 * δ - 3 + 2 * (degree α.val : ℝ)) *
        ‖derivative Ω α.val u x‖ ^ 2) := by
  rw [Extension.Classical.multiNorm_sq]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [termNorm, eLpNorm_two_sq]
  exact lintegral_congr fun x => power_length (Extension.Classical.p_pos x) δ α.val _

/-- The second displayed square, without a weight. -/
theorem local_sq (Ω : Region) (s : ℕ) (u : X → E) :
    unweightedNorm Ω s u ^ 2 =
      ∑ α : JetIndex s, eLpNorm (derivative Ω α.val u) 2 (volume.restrict (Ω : Set X)) ^ 2 :=
  unweightedNorm_sq Ω s u

/-- The primed square, with the base `(1 + |x|²)^(1/2)`. -/
theorem primed_sq (Ω : Region) (s : ℕ) (δ : ℝ) (u : X → E) :
    weightedNorm Ω s δ u ^ 2 = ∑ α : JetIndex s, ∫⁻ x in (Ω : Set X),
      ENNReal.ofReal (√(1 + ‖x‖ ^ 2) ^ (-2 * δ - 3 + 2 * (degree α.val : ℝ)) *
        ‖derivative Ω α.val u x‖ ^ 2) := by
  rw [weightedNorm_sq]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eLpNorm_two_sq]
  exact lintegral_congr fun x => power_length (weight_pos x) δ α.val _

/-- The spaces consist of classes: finiteness and the sizes only depend on the class. -/
theorem size_congr [CompleteSpace E] (hu : LocalSobolev Ω s u) (he : u =ᵐ[vol Ω] v) (δ : ℝ) :
    multiNorm Ω s δ u = multiNorm Ω s δ v ∧ unweightedNorm Ω s u = unweightedNorm Ω s v ∧
      weightedNorm Ω s δ u = weightedNorm Ω s δ v :=
  ⟨(Extension.Classical.norms_congr hu he δ).1, hu.unweighted_congr he, hu.norm_congr he⟩

/-! ### The empty ball -/

theorem ball_zero : ball 0 = ⊥ := by
  ext x
  exact ⟨fun h => absurd (norm_nonneg x) (not_le.mpr h), fun h => h.elim⟩

theorem vol_ball_zero : vol (ball 0) = 0 := by
  rw [ball_zero]
  exact Measure.restrict_empty

/-- All sizes on `B₀ = ∅` are zero. -/
theorem sizes_ball_zero (s : ℕ) (δ : ℝ) (u : X → E) :
    multiNorm (ball 0) s δ u = 0 ∧ unweightedNorm (ball 0) s u = 0 ∧
      weightedNorm (ball 0) s δ u = 0 := by
  have hz : (0 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [multiNorm, multiSq, Finset.sum_eq_zero fun α _ => ?_, hz]
    rw [termNorm, vol_ball_zero, eLpNorm_measure_zero, zero_pow two_ne_zero]
  · rw [unweightedNorm, unweightedSq, Finset.sum_eq_zero fun α _ => ?_, hz]
    rw [vol_ball_zero, eLpNorm_measure_zero, zero_pow two_ne_zero]
  · rw [weightedNorm, normSq, Finset.sum_eq_zero fun α _ => ?_, hz]
    rw [vol_ball_zero, eLpNorm_measure_zero, zero_pow two_ne_zero]

/-! ### One order of derivatives -/

/-- `|∂ʲu|` in the convention of this definition: each multi-index of degree `j` occurs once. -/
def orderLength (Ω : Region) (j : ℕ) (u : X → E) (x : X) : ℝ :=
  √(∑ α ∈ Finset.univ.filter (fun α : JetIndex j => degree α.val = j),
    ‖derivative Ω α.val u x‖ ^ 2)

theorem orderLength_sq (Ω : Region) (j : ℕ) (u : X → E) (x : X) :
    orderLength Ω j u x ^ 2 = ∑ α ∈ Finset.univ.filter (fun α : JetIndex j => degree α.val = j),
      ‖derivative Ω α.val u x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The ordered tuples of derivatives, whose order zero is the field itself. -/
theorem ordered_order_zero (Ω : Region) (u : X → E) (x : X) (σ : StringIndex 0) :
    ordered Ω 0 u x σ = u x ∧ ‖ordered Ω 0 u x‖ = ‖u x‖ := by
  refine ⟨ordered_zero σ Ω u x, ?_⟩
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [ordered_norm_sq, Fintype.sum_unique]
  exact congrArg (fun e : E => ‖e‖ ^ 2) (ordered_zero default Ω u x)

/-! ### The Euclidean metric -/

section Metric

open scoped Matrix.Norms.Frobenius

/-- The component array of the Euclidean metric `e`. -/
def euclidean : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- `|g - e|` is the square sum over all nine entries. -/
theorem metric_distance (G : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖G - euclidean‖ = √(∑ i, ∑ j, (G i j - if i = j then 1 else 0) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (G - euclidean)), frobenius_norm_sq]
  simp only [euclidean, Matrix.sub_apply, Matrix.one_apply]

end Metric

end Curvature.Extension.DatumNorms
