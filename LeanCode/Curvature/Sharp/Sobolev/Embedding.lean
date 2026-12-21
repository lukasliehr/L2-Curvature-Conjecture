import Curvature.Sharp.Sobolev.Split
import Curvature.Sobolev.Interpolation

/-!
# The plane Sobolev inequality from Fourier moments

A positive upper bound for the homogeneous moment can be arbitrarily
close to its norm. Passing to the limit from above treats all zero
cases without dividing by the moment.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal NNReal Real Topology InnerProductSpace SchwartzMap ComplexConjugate
noncomputable section

namespace Curvature.Sharp.PlaneSobolev
open Curvature.Sobolev (L2Class Hs Gradient HasWeakGradient Complexified weight)

variable {s t a b : ℝ} {E : Type*} [NormedAddCommGroup E]


variable [InnerProductSpace ℂ E] [CompleteSpace E]

theorem embedding_positive (hs : s ∈ Ioo (0:ℝ) 1) (u : L2Class 2 E)
    (hu : MemLp (homogeneousWeight s u) 2) {B : ℝ} (hB : 0 < B)
    (h : eLpNorm (homogeneousWeight s u) 2 volume ≤ ENNReal.ofReal B) :
    eLpNorm (⇑(𝓕⁻ u : L2Class 2 E)) (ENNReal.ofReal (p s)) volume ≤
      ENNReal.ofReal (C s) * ENNReal.ofReal B := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hp := p_pos hs
  have hD := D_pos hs
  rw [← ENNReal.rpow_le_rpow_iff hp,norm_power hp,layer_cake
    (Lp.stronglyMeasurable (𝓕⁻ u : L2Class 2 E)).measurable.aemeasurable hp,← constant_power hs hB.le]
  refine mul_le_mul_right (le_trans (lintegral_mono_ae (g := fun t =>
    4 * ∫⁻ ξ, layer s (2*D s*B) u t ξ) ?_) ?_) _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using split hs u hu h hB ht
  · rw [lintegral_const_mul' _ _ (by norm_num : (4:ℝ≥0∞) ≠ ⊤),
      power_bound hs (by positivity) (Lp.stronglyMeasurable u)]
    exact mul_le_mul_right (mul_le_mul_right (pow_le_pow_left₀ zero_le h 2) _) _

theorem embedding_moment (hs : s ∈ Ioo (0:ℝ) 1) (u : L2Class 2 E)
    (hu : MemLp (homogeneousWeight s u) 2) :
    eLpNorm (⇑(𝓕⁻ u : L2Class 2 E)) (ENNReal.ofReal (p s)) volume ≤
      ENNReal.ofReal (C s) * eLpNorm (homogeneousWeight s u) 2 volume := by
  let A := eLpNorm (homogeneousWeight s u) 2 volume
  have he : ENNReal.ofReal A.toReal = A := ENNReal.ofReal_toReal hu.2.ne
  have ht : Tendsto (fun b : ℝ => ENNReal.ofReal (C s) * ENNReal.ofReal b)
      (𝓝[>] A.toReal) (𝓝 (ENNReal.ofReal (C s) * A)) := by
    have h : Tendsto ENNReal.ofReal (𝓝[>] A.toReal) (𝓝 A) := by
      have h := ENNReal.continuous_ofReal.tendsto A.toReal
      rw [he] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact embedding_positive hs u hu (ENNReal.toReal_nonneg.trans_lt hb)
    (he.symm.le.trans (ENNReal.ofReal_le_ofReal (mem_Ioi.mp hb).le))

theorem moment (hs : s ∈ Ioo (0:ℝ) 1) (f : H s E) :
    let u := (𝓕 (Hs.physical hs.1.le f) : L2Class 2 E)
    MemLp (homogeneousWeight s u) 2 ∧ eLpNorm (homogeneousWeight s u) 2 volume ≤ ‖f‖ₑ := by
  intro u
  have hm : AEStronglyMeasurable (homogeneousWeight s u) volume :=
    (continuous_radius.measurable.pow_const s).aestronglyMeasurable.smul (Lp.memLp u).1
  have he : eLpNorm (homogeneousWeight s u) 2 volume ≤ hSize s f.frequency := by
    apply eLpNorm_mono_ae
    filter_upwards [Hs.fourier_physical hs.1.le f] with ξ hξ
    have hr := radius_nonneg ξ
    have hw := Sobolev.weight_pos ξ
    change u ξ = _ at hξ
    rw [homogeneousWeight,hξ,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr (radius_le ξ) hs.1.le) (norm_nonneg _)
  rw [hSize_frequency] at he
  exact ⟨⟨hm,he.trans_lt enorm_lt_top⟩,he⟩

theorem embedding (hs : s ∈ Ioo (0:ℝ) 1) (f : H s E) :
    eLpNorm ⇑(Hs.physical hs.1.le f) (ENNReal.ofReal (p s)) volume ≤
      ENNReal.ofReal (C s) * ‖f‖ₑ := by
  have hh := embedding_moment hs _ (moment hs f).1
  rw [fourierInv_fourier_eq] at hh
  exact hh.trans (mul_le_mul_right (moment hs f).2 _)

theorem mem (hs : s ∈ Ioo (0:ℝ) 1) (f : H s E) :
    MemLp ⇑(Hs.physical hs.1.le f) (ENNReal.ofReal (p s)) volume :=
  ⟨(Lp.memLp _).1,(embedding hs f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)⟩

end Curvature.Sharp.PlaneSobolev
