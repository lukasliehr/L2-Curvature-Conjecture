import Curvature.LowReference.Bilinear.Contraction
import Curvature.LowReference.Trilinear.Cross
import Curvature.ProductSlab.Sources.MixedRules
import Curvature.Recovery.ArrayDual.Measures
import Curvature.Strategy.Provisional.Bounds

/-!
# Projected products on a product with radial data

For `st:fd180-2:bilinear`. The product has signed phases of slope at most two, the entries of the
array b have signed radial data, and `A = curl b + E` on the slab. For every smooth function φ the
norm of `A ∂φ` in `L²(dV)` is at most `4π P 𝔉 + ‖E‖_{L²_tL^∞} 𝔈`, where P is the sum of the
budgets, 𝔉 bounds the section gradient of φ on all full faces and 𝔈 bounds `‖dφ‖₂` on every leaf.
A finite array of functions costs its number of entries. For the curvature the array
`R(e_α,e_β,e_j,T) e_j b` is bounded by `64π P m` through the flux bound (B2).
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.Trilinear

open Angular (Space Sphere)
open Bel (ChartPoint)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Optical.Lapse (BorelArray curlArray slab)
open Optical.Lapse.Fields (len_continuousOn mixed_top_of_leaf tensorArray tensorArray_continuousOn)
open Optical.Lapse.Framed (entry_le_arrayNorm len len_nonneg)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open Strategy (Pair)
open Strategy.Provisional (Geometry PhasePair)
open WeylArray (epsilon)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S d Λ m : ℝ} (G : Geometry S d) {b E : Fin 3 × Pair → ChartPoint → ℝ}
  {f : ChartPoint → ℝ}

theorem slab_measurable {f : ChartPoint → ℝ} (hf : ContinuousOn f (slab S)) :
    AEStronglyMeasurable f G.dV :=
  ((Optical.Lapse.Fields.slab_aemeasurable (continuousOn_iff_continuous_restrict.mp
    hf).measurable).mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable

/-- The bulk norm of an array is at most the sum of the norms of its entries. -/
theorem bulk_entries {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ}
    (hU : ∀ i, ContinuousOn (U i) (slab S)) : G.bulk U ≤ ∑ i, eLpNorm (U i) 2 G.dV := by
  have h : eLpNorm (len U) 2 G.dV ≤ eLpNorm (∑ i, fun z => |U i z|) 2 G.dV :=
    eLpNorm_mono fun z => by
      rw [Real.norm_of_nonneg (len_nonneg _ _),Finset.sum_apply]
      exact (Strategy.norm_le_sum fun i => U i z).trans (le_abs_self _)
  refine h.trans ((eLpNorm_sum_le (fun i _ => slab_measurable G (hU i).abs) one_le_two).trans ?_)
  exact Finset.sum_le_sum fun i _ => (eLpNorm_norm (U i)).le

/-- The entry `∑ᵢ e_i b_a V_l^i` of the contraction of `curl b` with `dφ`, where `a = (l,p)`. -/
def curlEntry (b : Fin 3 × Pair → ChartPoint → ℝ) (f : ChartPoint → ℝ) (a : Fin 3 × Pair)
    (z : ChartPoint) : ℝ := ∑ i, G.ds (b a) i z * crossEntry G.toFramed f a.1 i z

/-- `(curl b) ∂φ = ∑ₗ ∑ₐ e_a b_l V_l^a` for every pair p. -/
theorem curl_contraction (p : Pair) (z : ChartPoint) :
    ∑ i, curlArray (G.d b) (i,p) z * G.ds f i z = ∑ l, curlEntry G b f (l,p) z := by
  simp only [curlArray,curlEntry,crossEntry,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  change epsilon i j l * G.ds (b (l,p)) j z * G.ds f i z =
    G.ds (b (l,p)) j z * (epsilon i j l * G.ds f i z)
  ring

section Radial

variable (hb : ∀ a, ContDiffOn ℝ ∞ (b a) (slab S)) (X : ∀ a, G.RadialData (b a))
  (h₂ : ∀ σ θ, ∀ z ∈ slab S, G.phases.slope σ θ z ≤ 2)
include hb

theorem curlEntry_continuous (hf : ContDiffOn ℝ ∞ f (slab S)) (a : Fin 3 × Pair) :
    ContinuousOn (curlEntry G b f a) (slab S) :=
  continuousOn_finsetSum _ fun i _ =>
    (G.ds_smooth (hb a) i).continuousOn.mul (crossEntry_continuous hf a.1 i)

include h₂

/-- The coarea estimate for one entry of the contraction with the curl. -/
theorem curlEntry_bound (hf : ContDiffOn ℝ ∞ f (slab S)) {L : ℝ≥0∞}
    (hL : ∀ σ θ v, eLpNorm ((G.phases.signed σ θ).null.angularLength (f ∘ incl)) 2
      (G.phases.face σ θ v) ≤ L) (a : Fin 3 × Pair) :
    eLpNorm (curlEntry G b f a) 2 G.dV ≤
      ENNReal.ofReal (4 * Real.pi) * L * ENNReal.ofReal (X a).budget :=
  G.framed_coarea (hb a) (X a) (fun i => (continuousOn_iff_continuous_restrict.mp
    (crossEntry_continuous hf a.1 i)).measurable) h₂ fun σ θ v => (eLpNorm_mono fun q => by
      exact (cross_le G.phases σ θ G.maximal hf a.1 q).trans (le_abs_self _)).trans (hL σ θ v)

/-- The part of the estimate with the curl. -/
theorem curlSum_bound (hf : ContDiffOn ℝ ∞ f (slab S)) {L : ℝ≥0∞}
    (hL : ∀ σ θ v, eLpNorm ((G.phases.signed σ θ).null.angularLength (f ∘ incl)) 2
      (G.phases.face σ θ v) ≤ L) :
    eLpNorm (∑ a, fun z => |curlEntry G b f a z|) 2 G.dV ≤
      ENNReal.ofReal (4 * Real.pi) * L * ENNReal.ofReal (∑ a, (X a).budget) := by
  refine (eLpNorm_sum_le (fun a _ => slab_measurable G
    (curlEntry_continuous G hb hf a).abs) one_le_two).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => (X a).budget_nonneg,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  exact (eLpNorm_norm (curlEntry G b f a)).le.trans (curlEntry_bound G hb X h₂ hf hL a)

end Radial

/-- The contraction of an array with a vector. -/
theorem contract_le {κ : Type*} [Fintype κ] (P : Fin 3 × κ → ℝ) (u : Fin 3 → ℝ) :
    arrayNorm (fun p => ∑ j, P (j,p) * u j) ≤ arrayNorm P * arrayNorm u := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _),?_⟩
  rw [mul_pow,DivCurl.arrayNorm_sq,DivCurl.arrayNorm_sq,Fintype.sum_prod_type_right,
    Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The part of the estimate with the remainder. -/
theorem remainder_bound (hc : G.toFields.Comparison Λ) (hE : ∀ a, ContinuousOn (E a) (slab S))
    (hf : ContDiffOn ℝ ∞ f (slab S)) {e : ℝ≥0∞} (he : ∀ t ∈ Icc 0 S, G.leafSize t 2 (G.ds f) ≤ e) :
    G.bulk (tensorArray E (G.ds f)) ≤ G.mixed 2 ⊤ E * e := by
  have cd (i) : ContinuousOn (G.ds f i) (slab S) := (G.ds_smooth hf i).continuousOn
  refine (hc.bulk_bounds (.of_continuous (tensorArray_continuousOn hE cd))).1.trans ?_
  refine (G.metricFamily.mixed_tensor (h₁ := 2) (h₂ := ⊤) (z₁ := ⊤) (z₂ := 2) hE cd (by simp)
    (by simp) two_ne_zero ENNReal.top_ne_zero).trans ?_
  exact mul_le_mul_right (mixed_top_of_leaf he) _

/-- The pointwise bound of `A ∂φ` with `A = curl b + E`. -/
theorem product_le {z : ChartPoint} (hA : ∀ a, G.pairs a z = curlArray (G.d b) a z + E a z) :
    len (fun (p : Pair) z => ∑ j, G.pairs (j,p) z * G.ds f j z) z ≤
      (∑ a, |curlEntry G b f a z|) + len (tensorArray E (G.ds f)) z := by
  have h₁ (p : Pair) : ∑ j, G.pairs (j,p) z * G.ds f j z =
      ∑ l, curlEntry G b f (l,p) z + ∑ j, E (j,p) z * G.ds f j z := by
    rw [← curl_contraction,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hA,add_mul]
  have h₄ : arrayNorm (fun p : Pair => ∑ l, curlEntry G b f (l,p) z) ≤
      ∑ a, |curlEntry G b f a z| := by
    refine (Strategy.norm_le_sum _).trans ?_
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
  rw [Optical.Lapse.Fields.len_tensorArray]
  change arrayNorm (fun p : Pair => ∑ j, G.pairs (j,p) z * G.ds f j z) ≤ _
  simp only [h₁]
  exact (DivCurl.arrayNorm_add _ _).trans (add_le_add h₄
    (contract_le (fun a => E a z) fun j => G.ds f j z))

/-- The scalar estimate for `A ∂φ` with `A = curl b + E`. -/
theorem scalar_bound (hb : ∀ a, ContDiffOn ℝ ∞ (b a) (slab S)) (X : ∀ a, G.RadialData (b a))
    (h₂ : ∀ σ θ, ∀ z ∈ slab S, G.phases.slope σ θ z ≤ 2)
    (hc : G.toFields.Comparison Λ) (hE : ∀ a, ContinuousOn (E a) (slab S))
    (hA : ∀ a, ∀ z ∈ slab S, G.pairs a z = curlArray (G.d b) a z + E a z)
    (hf : ContDiffOn ℝ ∞ f (slab S)) {L e : ℝ≥0∞}
    (hL : ∀ σ θ v, eLpNorm ((G.phases.signed σ θ).null.angularLength (f ∘ incl)) 2
      (G.phases.face σ θ v) ≤ L) (he : ∀ t ∈ Icc 0 S, G.leafSize t 2 (G.ds f) ≤ e) :
    G.bulk (fun (p : Pair) z => ∑ j, G.pairs (j,p) z * G.ds f j z) ≤
      ENNReal.ofReal (4 * Real.pi) * L * ENNReal.ofReal (∑ a, (X a).budget) +
        G.mixed 2 ⊤ E * e := by
  have cl : ContinuousOn (len (tensorArray E (G.ds f))) (slab S) := len_continuousOn
    (tensorArray_continuousOn hE fun i => (G.ds_smooth hf i).continuousOn)
  have h₅ : G.bulk (fun (p : Pair) z => ∑ j, G.pairs (j,p) z * G.ds f j z) ≤
      eLpNorm ((∑ a, fun z => |curlEntry G b f a z|) + len (tensorArray E (G.ds f))) 2 G.dV := by
    refine eLpNorm_mono_ae (G.ae_mem_slab.mono fun z hz => ?_)
    rw [Real.norm_of_nonneg (len_nonneg _ _),Pi.add_apply,Finset.sum_apply]
    exact (product_le G fun a => hA a z hz).trans (le_abs_self _)
  refine h₅.trans ((eLpNorm_add_le (Finset.aestronglyMeasurable_sum _ fun a _ =>
    slab_measurable G (curlEntry_continuous G hb hf a).abs) (slab_measurable G cl)
      one_le_two).trans ?_)
  exact add_le_add (curlSum_bound G hb X h₂ hf hL) (remainder_bound G hc hE hf he)

end Curvature.LowReference.Trilinear
