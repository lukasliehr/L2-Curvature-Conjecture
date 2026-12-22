import Curvature.Optical.Massive.Products.Heat.Static
import Curvature.Optical.Massive.Data.Optical

/-!
# Products on a time family, heat and Fourier comparison

Lemma 76.14 (`st:a16-massive:products`), part (2). The bound is
chosen before the field, family and time mode. It is valid for all
ranks in a given finite list. On transported faces use a joint
Borel representative in the bulk and the specified classes at
every time in the literal supremum.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X Cutoff)
open Sharp.Frame (Leaf ListSpace)
open Heat (Profiles)
open Heat.Parameter (Time Lists completed)
open Hodge (intervalMeasure)

variable {s C₀ h η : ℝ} {r : ℕ} {q : Mode} {f : Time s × X → ListSpace r}
    {u : Time s → Lists r} {ι : Type*} [Fintype ι]

def familyCost (C₀ : ℝ) (rank : ι → ℕ) (p : Profiles) :=
  1 + ∑ i, heatCost C₀ (rank i) p

theorem familyCost_one (C₀ : ℝ) (rank : ι → ℕ) (p : Profiles) :
    1 ≤ familyCost C₀ rank p :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => zero_le_one.trans (heatCost_one _ _ _))

theorem heatCost_le (C₀ : ℝ) (rank : ι → ℕ) (p : Profiles) (i : ι) :
    heatCost C₀ (rank i) p ≤ familyCost C₀ rank p :=
  (Finset.single_le_sum (f := fun b => heatCost C₀ (rank b) p)
    (fun _ _ => zero_le_one.trans (heatCost_one _ _ _)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem Family.heat_finite (F : Family C₀ h η s) (p : Profiles) (C : Cutoff)
    (rank : ι → ℕ) (i : ι) {g : Time s × X → ListSpace (rank i)} {v : Time s → Lists (rank i)}
    (hu : Admissible q g v) :
    (ENNReal.ofReal (familyCost C₀ rank p))⁻¹ * Xq C q g ≤ F.Y p q g ∧
    F.Y p q g ≤ ENNReal.ofReal (familyCost C₀ rank p) * Xq C q g :=
  F.heat_increase p C (heatCost_le C₀ rank p i) hu

namespace Face

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (D : Face C₀ h η s E M) (hc : h + η ≤ (2*C₀)⁻¹)
    (p : Profiles) (C : Cutoff)

theorem heat_P0 (hu : Admissible .two f u) :
    ∃ G : Time s × X → ListSpace r, StronglyMeasurable G ∧
      f =ᵐ[(intervalMeasure s).prod volume] G ∧
      (D.family hc).Y p .two f = (D.comparison hc).P0 p G ∧
      (ENNReal.ofReal (heatCost C₀ r p))⁻¹ * Xq C .two f ≤ (D.comparison hc).P0 p G ∧
      (D.comparison hc).P0 p G ≤ ENNReal.ofReal (heatCost C₀ r p) * Xq C .two f := by
  obtain ⟨G,hG,he,-⟩ := hu.borel
  have ha : Admissible .two G u := by
    refine ⟨hG.aestronglyMeasurable,fun _ => ?_,by simp⟩
    filter_upwards [hu.eq_ae,Measure.ae_ae_eq_curry_of_prod he] with t ht ht'
    exact ht.trans ht'
  have hy : (D.family hc).Y p .two f = (D.comparison hc).P0 p G := by
    rw [← D.P0_eq hc p ha hG,(D.family hc).Y_eq p hu,(D.family hc).Y_eq p ha]
  exact ⟨G,hG,he,hy,by rw [← hy]; exact (D.family hc).heat_comparison p C hu⟩

theorem heat_B0 (hu : Admissible .sup f u) :
    (D.family hc).Y p .sup f = (D.comparison hc).B0 p f ∧
    (ENNReal.ofReal (heatCost C₀ r p))⁻¹ * Xq C .sup f ≤ (D.comparison hc).B0 p f ∧
    (D.comparison hc).B0 p f ≤ ENNReal.ofReal (heatCost C₀ r p) * Xq C .sup f := by
  rw [← D.B0_eq hc p hu]
  exact ⟨rfl,(D.family hc).heat_comparison p C hu⟩

end Face
end Curvature.Optical.Massive
