import Curvature.ProductSlab.Sources.MixedRules
import Curvature.Recovery.ArrayDual.Measures
import Curvature.Recovery.TimeNorms

/-!
# Products on a unit length window

Lemma `st:fd171-2:products`. On each leaf Hölder's inequality for finitely many factors bounds the
norm of a product by the product of the norms. The slice norms are Borel in time, and Hölder's
inequality in time with exponents in `{2,∞}`, at most one of them two, gives the mixed norms. The
output exponent two costs only `s ≤ 1` if all time exponents are infinite. The norms are extended,
so that no finiteness is assumed. The factors are Borel arrays with their lengths. A Borel scalar is
an array with one label.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse.Fields

open Bel (ChartPoint ChartSpace)
open Framed (len len_nonneg)
open Recovery (extended_finite_product)

variable {s t : ℝ} {B : Fields s} {ι J : Type*} [Fintype ι] [Fintype J] {κ : J → Type*}
  [∀ j, Fintype (κ j)] {W : ι → ChartPoint → ℝ} {U : ∀ j, κ j → ChartPoint → ℝ}
  {p : ℝ≥0∞} {q P : J → ℝ≥0∞} {D : ℝ}

/-- The product inequality on a leaf. -/
theorem leafSize_products [Nonempty J] (hU : ∀ j, BorelArray s (U j)) (hD : 0 ≤ D)
    (hW : ∀ y ∈ slab s, len W y ≤ D * ∏ j, len (U j) y) (hp : p⁻¹ = ∑ j, (P j)⁻¹)
    (ht : t ∈ Icc 0 s) :
    B.leafSize t p W ≤ ENNReal.ofReal D * ∏ j, B.leafSize t (P j) (U j) := by
  have h := eLpNorm_finset_prod_le (μ := B.leaf t) (f := fun j x => len (U j) (t,x))
    (Finset.univ_nonempty (α := J)) hp.symm fun j _ => ((hU j).slice ht).aestronglyMeasurable
  refine (eLpNorm_mono_real (g := fun x => D * ∏ j, len (U j) (t,x)) fun x => ?_).trans ?_
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hW (t,x) ⟨ht,mem_univ x⟩
  · rw [← Real.enorm_of_nonneg hD]
    exact (eLpNorm_const_smul D _ p (B.leaf t)).le.trans (mul_le_mul_right h _)

/-- The product inequality for a time exponent with the reciprocal sum of the exponents of the
factors. -/
theorem MetricFamily.mixed_holder [Nonempty J] (H : B.MetricFamily)
    (hU : ∀ j, BorelArray s (U j)) (hD : 0 ≤ D)
    (hW : ∀ y ∈ slab s, len W y ≤ D * ∏ j, len (U j) y) (hp : p⁻¹ = ∑ j, (P j)⁻¹)
    {r : ℝ≥0∞} (hr : ∑ j, (q j)⁻¹ = r⁻¹) (hr₀ : r ≠ 0) :
    B.mixed r p W ≤ ENNReal.ofReal D * ∏ j, B.mixed (q j) (P j) (U j) := by
  have hm (j : J) : AEMeasurable (fun t => B.leafSize t (P j) (U j))
      (volume.restrict (Icc 0 s)) := H.leafSize_aemeasurable (hU j) (P j)
  have h := extended_finite_product Finset.univ (fun j _ => hm j) hr
  refine le_trans ?_ (mul_le_mul_right h (ENNReal.ofReal D))
  rw [← ProductSlab.TimeNorms.const_mul (Finset.aemeasurable_fun_prod _ fun j _ => hm j) hr₀]
  exact ProductSlab.TimeNorms.mono ((ae_restrict_iff' measurableSet_Icc).mpr
    (.of_forall fun t ht => leafSize_products hU hD hW hp ht))

/-- **Lemma** `st:fd171-2:products`. The bounds for arrays contain the ones for Borel scalars and
for Borel lengths, for which there is one label. -/
theorem MetricFamily.mixed_products [Nonempty J] (H : B.MetricFamily) (hs : s ≤ 1)
    (hU : ∀ j, BorelArray s (U j)) (hD : 0 ≤ D)
    (hW : ∀ y ∈ slab s, len W y ≤ D * ∏ j, len (U j) y) (hp : p⁻¹ = ∑ j, (P j)⁻¹)
    (hq : ∀ j, q j = 2 ∨ q j = ⊤) (hq₁ : ∀ i j, q i = 2 → q j = 2 → i = j) :
    B.mixed 2 p W ≤ ENNReal.ofReal D * ∏ j, B.mixed (q j) (P j) (U j) ∧
      ((∀ j, q j = ⊤) →
        B.mixed ⊤ p W ≤ ENNReal.ofReal D * ∏ j, B.mixed (q j) (P j) (U j)) := by
  have h₁ (h : ∀ j, q j = ⊤) :
      B.mixed ⊤ p W ≤ ENNReal.ofReal D * ∏ j, B.mixed (q j) (P j) (U j) :=
    H.mixed_holder hU hD hW hp (by simp [h]) ENNReal.top_ne_zero
  refine ⟨?_,h₁⟩
  by_cases h : ∃ j, q j = 2
  · obtain ⟨j,hj⟩ := h
    refine H.mixed_holder hU hD hW hp ?_ two_ne_zero
    rw [Finset.sum_eq_single j (fun i _ hi => ?_) fun h => (h (Finset.mem_univ j)).elim,hj]
    rw [(hq i).resolve_left fun h => hi (hq₁ i j h hj),ENNReal.inv_top]
  · exact (mixed_two_top hs p W).trans
      (h₁ fun j => (hq j).resolve_left fun hj => h ⟨j,hj⟩)

/-- The product bounds for Borel scalars. -/
theorem MetricFamily.scalar_products [Nonempty J] (H : B.MetricFamily) (hs : s ≤ 1)
    {w : ChartPoint → ℝ} {g : J → ChartPoint → ℝ}
    (hg : ∀ j, Measurable ((slab s).restrict (g j))) (hD : 0 ≤ D)
    (hw : ∀ y ∈ slab s, |w y| ≤ D * ∏ j, |g j y|) (hp : p⁻¹ = ∑ j, (P j)⁻¹)
    (hq : ∀ j, q j = 2 ∨ q j = ⊤) (hq₁ : ∀ i j, q i = 2 → q j = 2 → i = j) :
    B.mixed 2 p (fun _ : Unit => w) ≤
        ENNReal.ofReal D * ∏ j, B.mixed (q j) (P j) (fun _ : Unit => g j) ∧
      ((∀ j, q j = ⊤) → B.mixed ⊤ p (fun _ : Unit => w) ≤
        ENNReal.ofReal D * ∏ j, B.mixed (q j) (P j) (fun _ : Unit => g j)) :=
  H.mixed_products hs (fun j _ => hg j) hD (fun y hy => by simpa only [len_unit] using hw y hy)
    hp hq hq₁

end Curvature.Optical.Lapse.Fields
