import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.PNat.Basic

/-!
# Uniform bounds from the observer sums

Lemma 1.17 (`st:ff001-1:bounds`). The pointwise estimates pass to the
supremum and infimum over all times. An individual norm of order `j`
is a summand of the sum at the positive order `j+1`, so it is finite.
The time set can be any type. In the lemma it is `[0,b]`.
-/

open Set
open scoped ENNReal
noncomputable section

namespace Curvature.Introduction.Assembly

/-- Pointwise bounds on an arbitrary set of times. No sign of the
constants is needed for the passage to the extrema. -/
theorem observer_extrema {T : Type*} {C : ℝ} {A : ℕ+ → ℝ} {P : ℕ → ℝ≥0∞} (hP : ∀ m, P m < ⊤)
    {G V : T → ℝ≥0∞} {N : ℕ → T → ℝ≥0∞}
    (low : ∀ s, N 0 s + G s ≤ ENNReal.ofReal C)
    (volume : ∀ s, ENNReal.ofReal C⁻¹ ≤ V s)
    (high : ∀ s, ∀ m : ℕ+,
      ∑ j ∈ Finset.range (m+1), N j s ≤ ENNReal.ofReal (A m) * P m) :
    (∀ s, G s < ⊤ ∧ ∀ j, N j s < ⊤) ∧
    ((⨆ s, (N 0 s + G s)) ≤ ENNReal.ofReal C ∧ ENNReal.ofReal C < ⊤) ∧
    ENNReal.ofReal C⁻¹ ≤ (⨅ s, V s) ∧
    ∀ m : ℕ+, (⨆ s, ∑ j ∈ Finset.range (m+1), N j s) ≤ ENNReal.ofReal (A m) * P m ∧
      ENNReal.ofReal (A m) * P m < ⊤ := by
  have hf (m : ℕ+) : ENNReal.ofReal (A m) * P m < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hP m)
  refine ⟨fun s => ⟨(le_add_self.trans (low s)).trans_lt ENNReal.ofReal_lt_top,fun j => ?_⟩,
    ⟨iSup_le low,ENNReal.ofReal_lt_top⟩,le_iInf volume,fun m => ⟨iSup_le fun s => high s m,hf m⟩⟩
  refine lt_of_le_of_lt ?_ (hf j.succPNat)
  exact (Finset.single_le_sum_of_canonicallyOrdered (f := fun i => N i s)
    (Finset.mem_range.mpr (by simp only [Nat.succPNat_coe]; omega))).trans (high s j.succPNat)

/-- The statement on the closed interval `[0,b]` with positive constants. -/
theorem observer_bounds {b C : ℝ} (_ : 0 < b) (_ : 0 < C) (A : ℕ+ → Ioi (0:ℝ)) {P : ℕ → ℝ≥0∞}
    (hP : ∀ m, P m < ⊤) {G V : Icc 0 b → ℝ≥0∞} {N : ℕ → Icc 0 b → ℝ≥0∞}
    (low : ∀ s, N 0 s + G s ≤ ENNReal.ofReal C)
    (volume : ∀ s, ENNReal.ofReal C⁻¹ ≤ V s)
    (high : ∀ s, ∀ m : ℕ+,
      ∑ j ∈ Finset.range (m+1), N j s ≤ ENNReal.ofReal (A m).val * P m) :
    (∀ s, G s < ⊤ ∧ ∀ j, N j s < ⊤) ∧
    ((⨆ s, (N 0 s + G s)) ≤ ENNReal.ofReal C ∧ ENNReal.ofReal C < ⊤) ∧
    ENNReal.ofReal C⁻¹ ≤ (⨅ s, V s) ∧
    ∀ m : ℕ+, (⨆ s, ∑ j ∈ Finset.range (m+1), N j s) ≤ ENNReal.ofReal (A m).val * P m ∧
      ENNReal.ofReal (A m).val * P m < ⊤ :=
  observer_extrema (A := fun m => (A m).val) hP low volume high

end Curvature.Introduction.Assembly
