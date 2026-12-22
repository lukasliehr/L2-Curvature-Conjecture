import Curvature.Optical.Planar.Bands
import Curvature.Optical.Planar.Basic

/-!
# Comparing planar heat and Fourier Besov norms

Lemma `st:planar:besov-lemma`. The conversion between the two inner
measures costs a single factor √K. The comparison holds for all
extended sums, with the same constant in both directions and at
every time face.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Planar.Besov

open Sharp (Cutoff)
open Sharp.Frame (Leaf Slab SlabField)
open Heat (Profiles)
open Bands (Pq Phq realFourier fixedHeat fixedRealFourier comparisonCost)

variable {T K : ℝ} {a b r : ℕ} (p : Profiles) (C : Cutoff)

theorem combine {D H E : ℝ≥0∞}
    (h : (ENNReal.ofReal (√K))⁻¹ * D ≤ H ∧ H ≤ ENNReal.ofReal (√K) * D)
    (h' : (ENNReal.ofReal (Sharp.HeatComparison.cost K r p))⁻¹ * H ≤ E ∧
      E ≤ ENNReal.ofReal (Sharp.HeatComparison.cost K r p) * H) :
    (ENNReal.ofReal (comparisonCost K r p))⁻¹ * D ≤ E ∧
      E ≤ ENNReal.ofReal (comparisonCost K r p) * D := by
  rw [comparisonCost,ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_comm (ENNReal.ofReal (√K)),
    ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inl ENNReal.ofReal_ne_top),
    mul_assoc,mul_assoc]
  exact ⟨(mul_le_mul_right h.1 _).trans h'.1,h'.2.trans (mul_le_mul_right h.2 _)⟩

theorem fixed (L : Leaf K) (hL : L.density) (x : L.Pivot r) :
    (ENNReal.ofReal (comparisonCost K r p))⁻¹ * fixedHeat p L x ≤ fixedRealFourier C (L.read r x) ∧
      fixedRealFourier C (L.read r x) ≤ ENNReal.ofReal (comparisonCost K r p) * fixedHeat p L x := by
  rw [Bands.fixedRealFourier_eq]
  exact combine p (Bands.fixed_comparison p L x) (Sharp.HeatComparison.fixed p C L hL x)

theorem slab (A : Slab K T) {q : ℝ≥0∞} (hq : 1 ≤ q) {F : SlabField a b}
    (hF : Bands.MeasurableField T F) (ha : Bands.Admissible A F) :
    (ENNReal.ofReal (comparisonCost K (a+b) p))⁻¹ * Pq p q A F ≤
      realFourier C q T (A.entries F) ∧
    realFourier C q T (A.entries F) ≤ ENNReal.ofReal (comparisonCost K (a+b) p) * Pq p q A F := by
  refine combine p (Bands.mixed_comparison p q A hF ha) ?_
  rw [Bands.Phq_eq p q A ha,← Bands.mixedFourier_eq C q A hF]
  exact Sharp.HeatComparison.mixed p C A.time (Bands.joint A)
    (fun t => A.leaf_density t.property) hq _ (Bands.sample_measurable A hF)

theorem mixed (A : Geometry K T) (hρ : A.Density) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {F : SlabField a b} (hF : Bands.MeasurableField T F) (ha : Bands.Admissible (A.toSlab hρ) F) :
    (ENNReal.ofReal (comparisonCost K (a+b) p))⁻¹ * Pq p q (A.toSlab hρ) F ≤
      realFourier C q T (A.entries F) ∧
    realFourier C q T (A.entries F) ≤
      ENNReal.ofReal (comparisonCost K (a+b) p) * Pq p q (A.toSlab hρ) F :=
  slab p C (A.toSlab hρ) hq hF ha

theorem leaf (A : Geometry K T) (hρ : A.Density) (t : Heat.Parameter.Time T)
    (x : ((A.toSlab hρ).leaves t).Pivot r) :
    let L := (A.toSlab hρ).leaves t
    (ENNReal.ofReal (comparisonCost K r p))⁻¹ * fixedHeat p L x ≤ fixedRealFourier C (L.read r x) ∧
      fixedRealFourier C (L.read r x) ≤ ENNReal.ofReal (comparisonCost K r p) * fixedHeat p L x :=
  fixed p C _ ((A.toSlab hρ).leaf_density t.property) x

end Curvature.Optical.Planar.Besov
