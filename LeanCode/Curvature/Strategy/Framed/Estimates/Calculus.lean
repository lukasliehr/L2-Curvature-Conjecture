import Curvature.Optical.Lapse.Bounds.Norms
import Curvature.Strategy.Framed.Estimates.Budget

/-!
# Norm bounds of slab arrays on one leaf

For the lapse estimates of `st:fd154-3:lapse-low` and after it. A bound of a measurable function
in `L^p` by a real size is stable under sums, multiples and Hölder products. The lengths of the
differential, the Hessian and the second form are the lengths of smooth slab arrays.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Green.LogLapse (K dK P)
open Harmonic (X volumeMeasure)

section Bounds
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f g F : Y → ℝ} {p q r : ℝ≥0∞} {a b c : ℝ}

/-- A measurable function with an `L^p` norm of real size at most a. -/
structure NormBound (μ : Measure Y) (p : ℝ≥0∞) (f : Y → ℝ) (a : ℝ) : Prop where
  meas : AEStronglyMeasurable f μ
  nonneg : 0 ≤ a
  le : eLpNorm f p μ ≤ ENNReal.ofReal a

namespace NormBound

theorem add (h : NormBound μ p f a) (h' : NormBound μ p g b) (hp : 1 ≤ p) :
    NormBound μ p (fun x => f x + g x) (a+b) :=
  ⟨h.meas.add h'.meas,add_nonneg h.nonneg h'.nonneg,(eLpNorm_add_le h.meas h'.meas hp).trans
    (add_le_ofReal h.nonneg h'.nonneg h.le h'.le)⟩

theorem mul (h : NormBound μ p f a) (h' : NormBound μ q g b) (he : p⁻¹ + q⁻¹ = r⁻¹) :
    NormBound μ r (fun x => f x * g x) (a*b) :=
  ⟨h.meas.mul h'.meas,mul_nonneg h.nonneg h'.nonneg,
    eLpNorm_mul_le he h.meas h'.meas h.nonneg h.le h'.le⟩

theorem scale (h : NormBound μ p f a) (hc : 0 ≤ c) : NormBound μ p (fun x => c * f x) (c*a) :=
  ⟨h.meas.const_mul c,mul_nonneg hc h.nonneg,
    ReferenceLapse.eLpNorm_scale hc (fun x => by rw [abs_mul,abs_of_nonneg hc]) h.le⟩

theorem weaken (h : NormBound μ p f a) (hb : a ≤ b) : NormBound μ p f b :=
  ⟨h.meas,h.nonneg.trans hb,h.le.trans (ENNReal.ofReal_le_ofReal hb)⟩

/-- A smaller function has the same bound. -/
theorem bound (h : NormBound μ p f a) (hF : ∀ x, |F x| ≤ f x) :
    eLpNorm F p μ ≤ ENNReal.ofReal a :=
  (eLpNorm_mono fun x => (hF x).trans (le_abs_self (f x))).trans h.le

theorem mono (h : NormBound μ p f a) (hm : AEStronglyMeasurable F μ) (hF : ∀ x, |F x| ≤ f x) :
    NormBound μ p F a := ⟨hm,h.nonneg,h.bound hF⟩

end NormBound

theorem split_le {x y z : ℝ≥0∞} (h : x + y ≤ z) : x ≤ z ∧ y ≤ z :=
  ⟨le_self_add.trans h,le_add_self.trans h⟩

end Bounds

section Exponents

theorem holder_four_four : (4:ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
  have h := inv_add_of_real (x := 4) (y := 4) (w := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rwa [ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat] at h

theorem holder_six_three : (6:ℝ≥0∞)⁻¹ + 3⁻¹ = 2⁻¹ := by
  have h := inv_add_of_real (x := 6) (y := 3) (w := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rwa [ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat] at h

theorem holder_six_two : (6:ℝ≥0∞)⁻¹ + 2⁻¹ = (3/2)⁻¹ := (add_comm _ _).trans holder_two_six

theorem holder_top (p : ℝ≥0∞) : p⁻¹ + ⊤⁻¹ = p⁻¹ := by rw [ENNReal.inv_top,add_zero]

end Exponents

section Arrays
variable {ι : Type*} [Fintype ι]

/-- Entries with a common factor have the length with this factor. -/
theorem arrayNorm_le_factor {P Q : ι → ℝ} {c : ℝ} (h : ∀ i, |P i| ≤ c * |Q i|) :
    arrayNorm P ≤ c * arrayNorm Q := by
  by_cases hc : 0 ≤ c
  · rw [arrayNorm,arrayNorm,← Real.sqrt_sq hc,← Real.sqrt_mul (sq_nonneg c),Finset.mul_sum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rw [← sq_abs (P i),← sq_abs (Q i),← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  · have hP : ∀ i, P i = 0 := fun i => abs_nonpos_iff.mp ((h i).trans
      (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hc).le (abs_nonneg _)))
    have hQ : ∀ i, Q i = 0 := fun i => by
      by_contra hn
      exact absurd ((abs_nonneg _).trans (h i))
        (not_le.mpr (mul_neg_of_neg_of_pos (not_le.mp hc) (abs_pos.mpr hn)))
    simp [arrayNorm,hP,hQ]

end Arrays

namespace Framed

variable {s : ℝ} (B : Framed s) {t : ℝ} {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ}
    {f : ChartPoint → ℝ} {p : ℝ≥0∞} {a : ℝ}

/-- The entries of the leaf Hessian as an array. -/
def hessArray (f : ChartPoint → ℝ) (i : Fin 3 × Fin 3) : ChartPoint → ℝ :=
  B.entry (B.hess f) i.1 i.2

/-- The entries of the second form as an array. -/
def secondArray (i : Fin 3 × Fin 3) : ChartPoint → ℝ := B.kk i.1 i.2

/-- The frame derivatives `T(a(e_i))` of the entries of `a = d log n`. -/
def rateArray (i : Fin 3) : ChartPoint → ℝ := B.dT (B.ds (fun z => Real.log (B.n z)) i)

theorem hessArray_smooth (hf : ContDiffOn ℝ ∞ f (slab s)) (i : Fin 3 × Fin 3) :
    ContDiffOn ℝ ∞ (B.hessArray f i) (slab s) := B.entry_smooth (B.hess_smooth hf) _ _

theorem secondArray_smooth (i : Fin 3 × Fin 3) : ContDiffOn ℝ ∞ (B.secondArray i) (slab s) :=
  B.kk_smooth _ _

variable (ht : t ∈ Icc 0 s)

theorem leafNorm_bound (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s)) (ha : 0 ≤ a)
    (h : B.leafNorm t p U ≤ ENNReal.ofReal a) :
    NormBound (volumeMeasure (B.leaf_riemannian ht)) p (fun x => len U (t,x)) a :=
  ⟨(len_continuous hU ht).aestronglyMeasurable,ha,(B.leafNorm_eq ht U).symm.trans_le h⟩

theorem differential_bound (hf : ContDiffOn ℝ ∞ f (slab s)) (ha : 0 ≤ a)
    (h : eLpNorm ((B.leaf_riemannian ht).differentialNorm fun y => f (t,y)) p
      (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal a) :
    NormBound (volumeMeasure (B.leaf_riemannian ht)) p (fun x => len (B.ds f) (t,x)) a := by
  rw [show (B.leaf_riemannian ht).differentialNorm (fun y => f (t,y)) = _ from
    funext fun x => B.differential_len hf ht x] at h
  exact ⟨(len_continuous (B.ds_smooth hf) ht).aestronglyMeasurable,ha,h⟩

theorem hessian_bound (hf : ContDiffOn ℝ ∞ f (slab s)) (ha : 0 ≤ a)
    (h : eLpNorm (P (B.leaf_riemannian ht) fun y => f (t,y)) p
      (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal a) :
    NormBound (volumeMeasure (B.leaf_riemannian ht)) p (fun x => len (B.hessArray f) (t,x)) a := by
  rw [show P (B.leaf_riemannian ht) (fun y => f (t,y)) = _ from
    funext fun x => B.hessian_len hf ht x] at h
  exact ⟨(len_continuous (B.hessArray_smooth hf) ht).aestronglyMeasurable,ha,h⟩

theorem second_bound (ha : 0 ≤ a) (h : eLpNorm (K (B.leaf_riemannian ht) (B.leafK t)) p
      (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal a) :
    NormBound (volumeMeasure (B.leaf_riemannian ht)) p (fun x => len B.secondArray (t,x)) a := by
  rw [show K (B.leaf_riemannian ht) (B.leafK t) = _ from funext fun x => B.K_eq ht x] at h
  exact ⟨(len_continuous B.secondArray_smooth ht).aestronglyMeasurable,ha,h⟩

end Framed
end Curvature.Optical.Lapse
