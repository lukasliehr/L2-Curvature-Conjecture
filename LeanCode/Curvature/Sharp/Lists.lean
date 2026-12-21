import Curvature.Sharp.Lists.Energy
import Curvature.Sharp.Lists.Coordinates
import Curvature.Sharp.Lists.Gradient
import Curvature.Sharp.Lists.Triangle

/-!
# Scalar products, complex conjugates and finite lists

Remark 23.2 (`st:sharp-a:lists`). The scalar estimate may be
applied separately to every input pair. The results can then be
combined with any fixed coefficient array. The sole extra factor
is the finite sum of absolute values of its entries.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

namespace Lists

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    (β : ι → κ → η → ℂ) {K : ℝ≥0∞}
    {A : Type*} [MeasurableSpace A] {μ : Measure A} {p q a : ℝ≥0∞} {r T : ℝ}

theorem lp [Fact (1 ≤ p)] (hq : 1 ≤ q) (f : ι → κ → Lp ℂ p μ)
    (h : ∀ i j, eLpNorm (f i j) q μ ≤ K) :
    eLpNorm (combine β (fun c => pinLp c μ p) f : Lp (EuclideanSpace ℂ η) p μ) q μ ≤
      ENNReal.ofReal (cost β) * K := by
  refine transfer β (fun c => pinLp c μ p) f (fun u : Lp ℂ p μ => eLpNorm u q μ)
    (fun u : Lp (EuclideanSpace ℂ η) p μ => eLpNorm u q μ) ?_ (class_triangle hq) ?_ h
  · rw [eLpNorm_congr_ae (Lp.coeFn_zero _ _ _),eLpNorm_zero]
  · intro c v z
    rw [class_scale,pinLp_norm]

theorem sobolev (s : ℝ) (f : ι → κ → H r ℂ)
    (h : ∀ i j, hSize s (f i j).frequency ≤ K) :
    hSize s (combine β (fun c => pinH c r) f).frequency ≤ ENNReal.ofReal (cost β) * K := by
  refine transfer β (fun c => pinH c r) f (fun u => hSize s u.frequency)
    (fun u => hSize s u.frequency) (h_zero _ _) (h_triangle _) ?_ h
  intro c v z
  rw [h_scale,pinH_size]

theorem spatial (C : Cutoff) (f : ι → κ → H r ℂ)
    (h : ∀ i j, spatialBesov C (f i j) ≤ K) :
    spatialBesov C (combine β (fun c => pinH c r) f) ≤ ENNReal.ofReal (cost β) * K := by
  refine transfer β (fun c => pinH c r) f (spatialBesov C)
    (spatialBesov C) ?_ (spatial_triangle C) ?_ h
  · simp [spatialBesov]
  · intro c v z
    rw [spatial_scale]
    simp only [spatialBesov,pinH_block]

theorem slab_estimate (C : Cutoff) (hq : 1 ≤ q) (s : ℝ) (ha : 1 ≤ a)
    (f : ι → κ → D T ℂ) (h : ∀ i j, besov C q s a (f i j) ≤ K) :
    besov C q s a (combine β (fun c => pinD c T) f) ≤ ENNReal.ofReal (cost β) * K := by
  refine transfer β (fun c => pinD c T) f (besov C q s a)
    (besov C q s a) (besov_zero ..) (besov_triangle C hq s ha) ?_ h
  intro c v z
  rw [besov_scale,pinD_size]

theorem physical_product (hq : 1 ≤ q)
    (v : A → EuclideanSpace ℂ ι) (w : A → EuclideanSpace ℂ κ)
    (hv : ∀ i j, AEStronglyMeasurable (fun x => v x i * w x j) μ)
    (h : ∀ i j, eLpNorm (fun x => v x i * w x j) q μ ≤ K) :
    eLpNorm (fun x => product β (v x) (w x)) q μ ≤ ENNReal.ofReal (cost β) * K := by
  let f := fun i j c => β i j c • (fun x => pin c (v x i * w x j))
  have hm (i j c) : AEStronglyMeasurable (f i j c) μ :=
    ((pin c).continuous.comp_aestronglyMeasurable (hv i j)).const_smul _
  have he : (fun x => product β (v x) (w x)) = ∑ i, ∑ j, ∑ c, f i j c := by
    funext x
    simp only [product,combine,f,Finset.sum_apply,Pi.smul_apply]
  rw [he,cost_eq,Finset.sum_mul]
  refine (eLpNorm_sum_le (fun i _ => Finset.aestronglyMeasurable_sum _ fun j _ =>
    Finset.aestronglyMeasurable_sum _ fun c _ => hm i j c) hq).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (eLpNorm_sum_le (fun j _ => Finset.aestronglyMeasurable_sum _ fun c _ =>
    hm i j c) hq).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.sum_mul]
  refine (eLpNorm_sum_le (fun c _ => hm i j c) hq).trans (Finset.sum_le_sum fun c _ => ?_)
  dsimp only [f]
  rw [eLpNorm_const_smul]
  exact mul_le_mul_right ((eLpNorm_congr_norm_ae (.of_forall fun _ => norm_pin c _)).trans_le
    (h i j)) _

end Lists
end Curvature.Sharp
