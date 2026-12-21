import Curvature.Sobolev.Ball.Bounds
import Curvature.Weighted.WeakCalculus.Product

/-!
# The H² norm and ordered weak derivatives

For `st:xb-205:ball-supremum` convert the full weak Cartesian assumption
to the data of the ball embedding. The comparison uses the permutation
bound for all coordinate words of length at most two.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Restart.BallSupremum

open Extension.Ball.Density (CartesianData OrderedData)
open Extension.Classical (Word toIndex sum_word_bounds)
open Weighted (X Region MemSobolev JetIndex derivative unweightedNorm vol)
open Sobolev.Ball (size Q)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω V : Region} {f : X → E} {U : Weighted.Index → X → E} {m : ℕ}

theorem cartesian (hf : MemSobolev Ω m f) :
    CartesianData Ω m 2 f (fun α => derivative Ω α f) :=
  fun α ha => ⟨hf.1.weak ⟨α,ha⟩,(hf.1.derivative_local ⟨α,ha⟩).aestronglyMeasurable,
    Weighted.unweightedNorm_finite_iff.mp hf.2 ⟨α,ha⟩⟩

theorem memSobolev (h : CartesianData Ω m 2 f U) : MemSobolev Ω m f := by
  have hd (a : JetIndex m) : MemLp (derivative Ω a.val f) 2 (vol Ω) :=
    (h _ a.property).2.ae_eq (Weighted.derivative_unique (h _ a.property).1).symm
  have hm : MemLp f 2 (vol Ω) := by simpa [Weighted.zeroIndex] using hd (Weighted.zeroIndex m)
  exact ⟨⟨fun _ hK _ => hm.mono_measure (Measure.restrict_mono_set _ hK),fun a =>
    ⟨_,fun _ hK _ => (hd a).mono_measure (Measure.restrict_mono_set _ hK),
      Weighted.derivative_spec (h _ a.property).1⟩⟩,
    Weighted.unweightedNorm_finite_iff.mpr fun a => (hd a).2⟩

theorem restrict (hf : MemSobolev Ω m f) (hV : V ≤ Ω) :
    MemSobolev V m f ∧ unweightedNorm V m f ≤ unweightedNorm Ω m f := by
  have he : unweightedNorm V m f ≤ unweightedNorm Ω m f := by
    refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun a _ => ?_) (by positivity)
    rw [eLpNorm_congr_ae (hf.1.derivative_restrict hV (Weighted.mem_indices.mp a.property))]
    exact pow_le_pow_left₀ (by positivity)
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hV)) _
  exact ⟨⟨hf.1.restrict hV,he.trans_lt hf.2⟩,he⟩

theorem H_sq (h : CartesianData Ω m 2 f U) :
    (unweightedNorm Ω m f).toReal ^ 2 = ∑ a : JetIndex m, size Ω (U a.val) ^ 2 := by
  rw [← ENNReal.toReal_pow,Weighted.unweightedNorm_sq,Weighted.unweightedSq,
    ENNReal.toReal_sum (fun a _ => ENNReal.pow_ne_top
      (Weighted.unweightedNorm_finite_iff.mp (memSobolev h).2 a).ne)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eLpNorm_congr_ae (Weighted.derivative_unique (h _ a.property).1),ENNReal.toReal_pow]
  rfl

variable {G : X → Sobolev.Gradient 3 E} {T : X → Extension.Ball.Density.Hessian 3 E}

theorem Q_le (hu : CartesianData Ω 2 2 f U) (h : OrderedData Ω 2 2 f G T) :
    Q Ω 2 f G T ≤ Real.sqrt 2 * (unweightedNorm Ω 2 f).toReal := by
  let a (α : JetIndex 2) := ENNReal.ofReal (size Ω (U α.val) ^ 2)
  have he (α : JetIndex 2) : a α ≠ ⊤ := ENNReal.ofReal_ne_top
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.sum_ne_top.mpr (fun α _ => he α)))
    (sum_word_bounds a).2
  rw [ENNReal.toReal_sum (fun σ _ => he (toIndex σ)),ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun α _ => he α)] at ht
  simp only [a,ENNReal.toReal_ofReal (sq_nonneg _),show (2:ℕ).factorial = 2 from rfl,
    Nat.cast_ofNat] at ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [Sobolev.Ball.Q_words h hu le_rfl,mul_pow,Real.sq_sqrt (by norm_num),H_sq hu]
  exact ht

end Curvature.Restart.BallSupremum
