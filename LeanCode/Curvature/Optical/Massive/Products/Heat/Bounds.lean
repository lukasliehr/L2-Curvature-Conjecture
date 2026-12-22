import Curvature.Optical.Massive.Products.Heat.Comparison
import Curvature.Optical.Massive.Data.Fields

/-!
# Uniform product estimates for the family norms

The heat constant is fixed by the rank, the comparison bound and
the profile. The comparison holds for extended sums and for both
admissibility conventions. The literal supremum keeps every time
value of every block.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X Cutoff)
open Sharp.Frame (Leaf ListSpace)
open Sharp.HeatComparison (cost one_le_cost)
open Heat (Profiles)
open Heat.Parameter (Time Lists completed)

def heatCost (C₀ : ℝ) (r : ℕ) (p : Profiles) := √2 * cost (4*C₀) r p

theorem heatCost_one (C₀ : ℝ) (r : ℕ) (p : Profiles) : 1 ≤ heatCost C₀ r p :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by norm_num)) (one_le_cost _ _ _)

namespace Family

variable {s C₀ h η : ℝ} {r : ℕ} {q : Mode} {f : Time s × X → ListSpace r}
    {u : Time s → Lists r} (F : Family C₀ h η s) (p : Profiles) (C : Cutoff)

theorem heat_bounds (hu : Admissible q f u) :
    realX C q u ≤ ENNReal.ofReal (heatCost C₀ r p) * F.Yq p q u ∧
    F.Yq p q u ≤ ENNReal.ofReal (heatCost C₀ r p) * realX C q u := by
  obtain ⟨hl,hr⟩ := F.area_compare p C hu
  obtain ⟨ha,hb⟩ := F.area_conversion p hu
  have hc : ENNReal.ofReal (cost (4*C₀) r p) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le (one_le_cost _ _ _))).ne'
  rw [ENNReal.inv_mul_le_iff hc ENNReal.ofReal_ne_top] at hl
  rw [heatCost,ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_assoc,mul_assoc]
  refine ⟨?_,hb.trans (mul_le_mul_right hl _)⟩
  exact (hr.trans (mul_le_mul_right ha _)).trans_eq (mul_left_comm _ _ _)

theorem heat_comparison (hu : Admissible q f u) :
    (ENNReal.ofReal (heatCost C₀ r p))⁻¹ * Xq C q f ≤ F.Y p q f ∧
    F.Y p q f ≤ ENNReal.ofReal (heatCost C₀ r p) * Xq C q f := by
  have hc := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le (heatCost_one C₀ r p))).ne'
  rw [Xq_eq C hu,F.Y_eq p hu,ENNReal.inv_mul_le_iff hc ENNReal.ofReal_ne_top]
  exact F.heat_bounds p C hu

theorem heat_increase {B : ℝ} (hb : heatCost C₀ r p ≤ B) (hu : Admissible q f u) :
    (ENNReal.ofReal B)⁻¹ * Xq C q f ≤ F.Y p q f ∧
    F.Y p q f ≤ ENNReal.ofReal B * Xq C q f := by
  obtain ⟨hl,hr⟩ := F.heat_comparison p C hu
  have he := ENNReal.ofReal_le_ofReal hb
  exact ⟨(mul_le_mul_left (ENNReal.inv_le_inv.mpr he) _).trans hl,
    hr.trans (mul_le_mul_left he _)⟩

/-- The area spectral block in fixed list coordinates. -/
def spectral (u : Time s → Lists r) (j : ℕ) (t : Time s) :=
  (F.leaf t).read r (Sharp.Bands.spectral (F.leaf t) C j (F.pivot u t))

theorem heat_measurable (hu : Admissible q f u) (j : ℕ) :
    StronglyMeasurable[completed s] u ∧
    StronglyMeasurable[completed s] (fun t => Sharp.realProject C j (u t)) ∧
    StronglyMeasurable[completed s] (F.spectral C u j) ∧
    StronglyMeasurable[completed s] (F.block p u j) ∧
    Measurable[completed s,_] (fun t => ‖Sharp.Bands.spectral (F.leaf t) C j (F.pivot u t)‖ₑ) ∧
    Measurable[completed s,_] (fun t => ‖F.areaBlock p u j t‖ₑ) := by
  obtain ⟨hh,hb⟩ := F.block_measurable p hu j
  obtain ⟨hf,hs,_⟩ := Sharp.Bands.prescribed F.time F.joint C j (C.band j) hu.stronglyMeasurable
  exact ⟨hu.stronglyMeasurable,hf,hs,hh,(F.prescribed p C hu j).2.1,hb⟩

variable {ι : Type*} [Fintype ι] {a b : ι → ℕ}

theorem projected_measurable {R : F.Bundle a b} {g : Time s × X → Ambient a b}
    (hg : F.Valid R q g) (j : ℕ) :
    StronglyMeasurable[completed s] (Fourier.ProductL2.slice volume g) ∧
    StronglyMeasurable[completed s]
      (fun t => Sharp.realProject C j (Fourier.ProductL2.slice volume g t)) :=
  ⟨hg.1.stronglyMeasurable,hg.1.real_project C j⟩

theorem tensor_heat {a b : ℕ} (q : Mode) (G : Sharp.Interface.Field s a b)
    (hG : Sharp.Interface.Lebesgue G)
    (hL : Required q (Sharp.Interface.admissible F.leaf G)) :
    let g := Sharp.Interface.entries F.leaf G
    let v := Sharp.Interface.lists F.leaf G
    (∀ j, StronglyMeasurable[completed s] v ∧
      StronglyMeasurable[completed s] (fun t => Sharp.realProject C j (v t)) ∧
      StronglyMeasurable[completed s] (F.spectral C v j) ∧
      StronglyMeasurable[completed s] (F.block p v j) ∧
      Measurable[completed s,_] (fun t => ‖Sharp.Bands.spectral (F.leaf t) C j (F.pivot v t)‖ₑ) ∧
      Measurable[completed s,_] (fun t => ‖F.areaBlock p v j t‖ₑ)) ∧
    (ENNReal.ofReal (heatCost C₀ (a+b) p))⁻¹ * Xq C q g ≤ F.Y p q g ∧
    F.Y p q g ≤ ENNReal.ofReal (heatCost C₀ (a+b) p) * Xq C q g := by
  intro g v
  have hu : Admissible q g v := (area_admissible F).mpr ⟨(F.entries_iff G).mpr hG,hL⟩
  exact ⟨F.heat_measurable p C hu,F.heat_comparison p C hu⟩

end Family
end Curvature.Optical.Massive
