import Curvature.Cartan.Remainder.SourceNorms
import Curvature.Recovery.Order.LeafArrays
import Curvature.Recovery.Remainder.Factors

/-!
# The flux and the source on a leaf with small fields

Steps 1 and 3 of `st:a20-cartan-remainder:window`. The bounds (LB1) on one leaf are used through the
record `LevelSizes`. The time bracket gives `|TE₀| ≤ c (|TA| + |dTB| + |a||TB| + (|k| + |𝒜|)|dB|)`,
which is small in `L²` with the exponents `3,6` in both products. The bounds for `X`, `Y`, `U`
follow from the triangle inequality and interpolation. The products are then quadratically small.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Cartan.Remainder

open Connection (Level Mat Setting)
open DivCurl (arrayNorm arrayNorm_add arrayNorm_nonneg)
open Harmonic (X volumeMeasure)
open Recovery

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-! ### The time bracket -/

section Pointwise

variable (C : Setting I g t) {B : Fin 3 → M → Mat} (p : M)

/-- The bracket coefficient `k + q` is bounded by the second form and the full connection. -/
theorem bracket_coefficient_le : arrayNorm (bracketField C p) ≤
    arrayNorm (secondField C p) + arrayNorm (connectionField C p) := by
  have h := arrayNorm_add (secondField C p)
    fun a : Fin 3 × Fin 3 => connectionField C p (0,a.2.succ,a.1.succ)
  refine h.trans (add_le_add le_rfl ?_)
  refine subarray_le (e := fun a : Fin 3 × Fin 3 => ((0:Fin 4),a.2.succ,a.1.succ)) ?_ _
  rintro ⟨i,l⟩ ⟨i',l'⟩ h
  simp only [Prod.mk.injEq,Fin.succ_inj,true_and] at h
  exact Prod.ext h.2 h.1

/-- The constant of the time bracket. -/
def bracketFactor : ℝ :=
  linearBound errorMap * (1 + linearBound (bracketSum (κ := Fin 3 × Fin 4 × Fin 4)))

theorem bracketFactor_nonneg : 0 ≤ bracketFactor :=
  mul_nonneg (linearBound_nonneg _) (add_nonneg zero_le_one (linearBound_nonneg _))

/-- The pointwise bound for `TE₀` from the time bracket. -/
theorem time_error_le (hB : ∀ l u v, SmoothScalar I fun p => B l p u v) :
    arrayNorm (time C (curlError C B) p) ≤ bracketFactor *
      (arrayNorm (time C (spatialField C) p) + arrayNorm (grad C (time C (matrices B)) p) +
        arrayNorm (accelerationField C p) * arrayNorm (time C (matrices B) p) +
        (arrayNorm (secondField C p) + arrayNorm (connectionField C p)) *
          arrayNorm (grad C (matrices B) p)) := by
  let b := linearBound (bracketSum (κ := Fin 3 × Fin 4 × Fin 4))
  have hb : 0 ≤ b := linearBound_nonneg _
  let u := arrayNorm (time C (spatialField C) p)
  let v := arrayNorm (bracketList C (matrices B) p)
  have hu : 0 ≤ u := arrayNorm_nonneg _
  have hv : 0 ≤ v := arrayNorm_nonneg _
  have h₁ : v ≤ arrayNorm (grad C (time C (matrices B)) p) +
      (arrayNorm (accelerationField C p) * arrayNorm (time C (matrices B) p) +
        arrayNorm (bracketField C p) * arrayNorm (grad C (matrices B) p)) := by
    refine (joined_length _ _ p).trans (add_le_add le_rfl ((joined_length _ _ p).trans ?_))
    exact (congrArg₂ (· + ·) (tensor_length _ _ p) (tensor_length _ _ p)).le
  have h₂ := mul_le_mul_of_nonneg_right (bracket_coefficient_le C p)
    (arrayNorm_nonneg (grad C (matrices B) p))
  rw [congrFun (error_time C hB) p]
  have h₃ : arrayNorm (joined (time C (spatialField C))
      (fun q => bracketSum (bracketList C (matrices B) q)) p) ≤ u + b * v :=
    (joined_length _ _ p).trans (add_le_add le_rfl (linearBound_le _ _))
  refine (linearBound_le errorMap _).trans ?_
  rw [bracketFactor,mul_assoc]
  refine mul_le_mul_of_nonneg_left (h₃.trans ?_) (linearBound_nonneg _)
  calc
    _ ≤ (1 + b) * (u + v) := by nlinarith only [hb,hu,hv,mul_nonneg hb hu]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (by positivity)

end Pointwise

/-! ### The sizes on one leaf -/

section Sizes

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {s : ℝ} {j : N → M}
  (C : Setting I g t) (L : Level I 𝓘(ℝ,X) t s j) (B : Fin 3 → M → Mat)

/-- The bounds (LB1) on one leaf that are used, with the common size `δ`. -/
structure LevelSizes (δ : ℝ≥0∞) : Prop where
  A₂ : levelSize C L 2 (spatialField C) ≤ δ
  A₆ : levelSize C L 6 (spatialField C) ≤ δ
  full : levelSize C L 6 (connectionField C) ≤ δ
  a₃ : levelSize C L 3 (accelerationField C) ≤ δ
  a₆ : levelSize C L 6 (accelerationField C) ≤ δ
  k₃ : levelSize C L 3 (secondField C) ≤ δ
  k₆ : levelSize C L 6 (secondField C) ≤ δ
  curvature : levelSize C L 2 (curvatureField C) ≤ δ
  dA : levelSize C L 2 (grad C (spatialField C)) ≤ δ
  TA : levelSize C L 2 (time C (spatialField C)) ≤ δ
  ddB : levelSize C L 2 (jet C 2 (matrices B)) ≤ δ
  dTB : levelSize C L 2 (grad C (time C (matrices B))) ≤ δ
  dB₂ : levelSize C L 2 (grad C (matrices B)) ≤ δ
  dB₆ : levelSize C L 6 (grad C (matrices B)) ≤ δ
  TB : levelSize C L 6 (time C (matrices B)) ≤ δ
  dE : levelSize C L 2 (grad C (curlError C B)) ≤ δ
  dA₀ : levelSize C L 3 (grad C (temporalField C)) ≤ δ

/-- The size of `TE₀` in `L²`. -/
def timeSize (δ : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal bracketFactor * (2 * δ + 3 * δ ^ 2)

variable {C B} {δ : ℝ≥0∞} (h : LevelSizes C L B δ)
  (hB : ∀ l u v, SmoothScalar I fun p => B l p u v)
include h hB

/-- **Step 1 for `TE₀`.** -/
theorem LevelSizes.time_error : levelSize C L 2 (time C (curlError C B)) ≤ timeSize δ := by
  have hj := L.smooth.continuous
  have hb : SmoothArray I (matrices B) := fun a => hB a.1 a.2.1 a.2.2
  obtain ⟨sA,-,sF,-,sa,-⟩ := fields_smooth C
  have mTA := level_measurable hj (sA.time (C := C))
  have mdTB := level_measurable hj ((hb.time (C := C)).grad (C := C))
  have ma := level_measurable hj sa
  have mTB := level_measurable hj (hb.time (C := C))
  have mk := level_measurable hj (secondField_smooth C)
  have mF := level_measurable hj sF
  have mdB := level_measurable hj (hb.grad (C := C))
  have h₁ := (holder_two (ν := volumeMeasure (C.spatial L)) ma mTB Exponent.three_six).trans
    (mul_le_mul' h.a₃ h.TB)
  have h₂ := (holder_two (ν := volumeMeasure (C.spatial L)) (mk.add mF) mdB
    Exponent.six_three).trans (mul_le_mul' (norm_add_le_of mk mF (by norm_num) h.k₆ h.full)
      (three_le mdB h.dB₂ h.dB₆))
  have h₃ := norm_add_le_of ((mTA.add mdTB).add (ma.mul mTB)) ((mk.add mF).mul mdB) one_le_two
    (norm_add_le_of (mTA.add mdTB) (ma.mul mTB) one_le_two
      (norm_add_le_of mTA mdTB one_le_two h.TA h.dTB) h₁) h₂
  have h₄ : levelSize C L 2 (time C (curlError C B)) ≤ ENNReal.ofReal bracketFactor *
      (δ + δ + δ * δ + (δ + δ) * δ) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 2).trans
      (mul_le_mul_right h₃ _)
    rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
    exact (time_error_le C (j x) hB).trans
      (mul_le_mul_of_nonneg_left (Real.le_norm_self _) bracketFactor_nonneg)
  refine h₄.trans_eq (congrArg _ ?_)
  ring

/-- The bounds for the three arrays of step 1. -/
theorem LevelSizes.arrays : eLpNorm (fun x => lowX C B (j x)) 3 (volumeMeasure (C.spatial L)) ≤
      4 * δ ∧
    eLpNorm (fun x => lowX C B (j x)) 6 (volumeMeasure (C.spatial L)) ≤ 4 * δ ∧
    eLpNorm (fun x => lowY C B (j x)) 6 (volumeMeasure (C.spatial L)) ≤ 6 * δ ∧
    eLpNorm (fun x => lowU C B (j x)) 2 (volumeMeasure (C.spatial L)) ≤
      6 * δ + timeSize δ := by
  have hj := L.smooth.continuous
  have hb : SmoothArray I (matrices B) := fun a => hB a.1 a.2.1 a.2.2
  have he := curlError_smooth C hB
  obtain ⟨sA,-,sF,sR,sa,-⟩ := fields_smooth C
  have mA := level_measurable hj sA
  have mdB := level_measurable hj (hb.grad (C := C))
  have mk := level_measurable hj (secondField_smooth C)
  have ma := level_measurable hj sa
  have mF := level_measurable hj sF
  have mTB := level_measurable hj (hb.time (C := C))
  have mR := level_measurable hj sR
  have mdA := level_measurable hj (sA.grad (C := C))
  have mTA := level_measurable hj (sA.time (C := C))
  have mddB := level_measurable hj (hb.jet (C := C) 2)
  have mdTB := level_measurable hj ((hb.time (C := C)).grad (C := C))
  have mw := level_measurable hj (he.time (C := C))
  have mdE := level_measurable hj (he.grad (C := C))
  have x₃ := norm_add_le_of ((mA.add mdB).add mk) ma (by norm_num)
    (norm_add_le_of (mA.add mdB) mk (by norm_num) (norm_add_le_of mA mdB (by norm_num)
      (three_le mA h.A₂ h.A₆) (three_le mdB h.dB₂ h.dB₆)) h.k₃) h.a₃
  have x₆ := norm_add_le_of ((mA.add mdB).add mk) ma (by norm_num)
    (norm_add_le_of (mA.add mdB) mk (by norm_num) (norm_add_le_of mA mdB (by norm_num)
      h.A₆ h.dB₆) h.k₆) h.a₆
  have mX := ((mA.add mdB).add mk).add ma
  have y₆ := norm_add_le_of (mX.add mF) mTB (by norm_num)
    (norm_add_le_of mX mF (by norm_num) x₆ h.full) h.TB
  have m₄ := ((mR.add mdA).add mTA).add mddB
  have u₂ := norm_add_le_of ((m₄.add mdTB).add mw) mdE one_le_two
    (norm_add_le_of (m₄.add mdTB) mw one_le_two (norm_add_le_of m₄ mdTB one_le_two
      (norm_add_le_of ((mR.add mdA).add mTA) mddB one_le_two (norm_add_le_of (mR.add mdA) mTA
        one_le_two (norm_add_le_of mR mdA one_le_two h.curvature h.dA) h.TA) h.ddB) h.dTB)
      (h.time_error L hB)) h.dE
  exact ⟨x₃.trans_eq (by ring),x₆.trans_eq (by ring),y₆.trans_eq (by ring),u₂.trans_eq (by ring)⟩

end Sizes

end Curvature.Cartan.Remainder
