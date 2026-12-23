import Curvature.ProductSlab.Potential.Data
import Curvature.ProductSlab.Sources.LapseInputs
import Curvature.Strategy.Framed.Estimates.Budget

/-!
# Low norms of the framed coefficients on every leaf

Lemma `st:fd154-4:coefficients`. The essential bounds in time hold on every leaf, caps included,
since the arrays are continuous. The Sobolev inequality for arrays with comparison constant two
gives the sixth norms, and the exponents in between follow by interpolation.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Framed (len)
open GlobalChart (sobolevFactor)
open Harmonic (X)
open ReferenceLapse (one_le_sobolev)

namespace PotentialData

variable {P : PotentialParameters} {S m : ℝ} (D : PotentialData P S m) {t : ℝ}

/-- The bound of `dn` at every point of the slab. -/
theorem gradient_le {z : ChartPoint} (hz : z ∈ slab S) : len (D.ds D.n) z ≤ P.L*m := by
  have h₀ : 0 ≤ P.L*m := mul_nonneg (zero_le_one.trans P.one_le_L) D.size.le
  have h : ENNReal.ofReal (len (D.ds D.n) z) ≤ ENNReal.ofReal (P.L*m) :=
    (le_iSup₂ (f := fun z (_ : z ∈ slab S) => ENNReal.ofReal (len (D.ds D.n) z)) z hz).trans
      (le_add_self.trans D.gradient)
  exact (ENNReal.ofReal_le_ofReal_iff h₀).mp h

variable (ht : t ∈ Icc 0 S)
include ht

theorem rate_leaf : D.leafNorm t 2 (D.dt D.pairs) ≤ ENNReal.ofReal m := by
  have h := D.leaf_bound (fun i => (D.timeArray_smooth D.pairs_smooth i).continuousOn) (p := 2)
    (by norm_num) ht
  rw [ENNReal.ofReal_ofNat] at h
  exact h.trans D.rate

theorem gradient_leaf : D.leafNorm t 2 (D.ds D.n) ≤ ENNReal.ofReal (P.L*m) := by
  have h := D.leaf_bound (fun i => (D.ds_smooth D.lapse_smooth i).continuousOn) (p := 2)
    (by norm_num) ht
  rw [ENNReal.ofReal_ofNat] at h
  exact h.trans (le_self_add.trans D.gradient)

/-- All norms of `dn` from the second on. -/
theorem gradient_norm {p : ℝ≥0∞} (hp : 2 ≤ p) :
    D.leafNorm t p (D.ds D.n) ≤ ENNReal.ofReal (P.L*m) := by
  refine Fields.leafSize_between (z₀ := 2) (z₁ := ⊤)
    (.of_continuous fun i => (D.ds_smooth D.lapse_smooth i).continuousOn) ht two_ne_zero hp le_top
    (D.gradient_leaf ht) ?_
  rw [Fields.leafSize,eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact D.gradient_le ⟨ht,mem_univ x⟩

theorem temporal_six :
    D.leafNorm t 6 D.pairs₀ ≤ ENNReal.ofReal (sobolevFactor 2 * m) := by
  have H := D.toNormalData.slice_bounds ht
  have hs : 0 ≤ sobolevFactor 2 := zero_le_one.trans (one_le_sobolev one_le_two)
  rw [ENNReal.ofReal_mul hs]
  exact (D.array_sobolev D.pairs₀_smooth ht one_le_two (D.flux ht).1
    (.inr (H.temporal.trans_lt ENNReal.ofReal_lt_top))).trans (mul_le_mul_right H.d_temporal _)

theorem spatial_norm {p : ℝ≥0∞} (hp : p ∈ Icc (2:ℝ≥0∞) 6) :
    D.leafNorm t p D.pairs ≤ ENNReal.ofReal ((1 + sobolevFactor 2) * m) := by
  have H := D.toNormalData.slice_bounds ht
  have hm := D.size.le
  have hs : 0 ≤ sobolevFactor 2 := zero_le_one.trans (one_le_sobolev one_le_two)
  have h₆ : D.leafNorm t 6 D.pairs ≤ ENNReal.ofReal (sobolevFactor 2 * m) := by
    rw [ENNReal.ofReal_mul hs]
    exact (D.array_sobolev D.pairs_smooth ht one_le_two (D.flux ht).1
      (.inl (H.spatial.trans_lt ENNReal.ofReal_lt_top))).trans (mul_le_mul_right H.d_spatial _)
  refine Fields.leafSize_between (z₀ := 2) (z₁ := 6)
    (.of_continuous fun i => (D.pairs_smooth i).continuousOn) ht two_ne_zero hp.1 hp.2
    (H.spatial.trans (ENNReal.ofReal_le_ofReal ?_)) (h₆.trans (ENNReal.ofReal_le_ofReal ?_))
  · nlinarith [mul_nonneg hs hm]
  · nlinarith

end PotentialData

/-- **Lemma** `st:fd154-4:coefficients`. The constant depends on the parameters only. It is uniform
in the leaves, caps included, and in the exponent `p`. -/
theorem coefficient_bounds (P : PotentialParameters) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S m : ℝ} (D : PotentialData P S m), m ≤ 1 → ∀ t ∈ Icc 0 S, ∀ p ∈ Icc (2:ℝ≥0∞) 6,
      D.leafNorm t 2 D.R + D.leafNorm t 2 (D.d D.pairs) + D.leafNorm t 2 (D.dt D.pairs) +
          D.leafNorm t 6 D.pairs₀ + D.leafNorm t p D.pairs + D.leafNorm t 3 (D.ds D.n) ≤
        ENNReal.ofReal (C*m) := by
  have hs : 0 ≤ sobolevFactor 2 := zero_le_one.trans (one_le_sobolev one_le_two)
  have hL := P.one_le_L
  refine ⟨1 + 1 + 1 + sobolevFactor 2 + (1 + sobolevFactor 2) + P.L,by linarith,?_⟩
  intro S m D _ t ht p hp
  have H := D.toNormalData.slice_bounds ht
  have hm := D.size.le
  have h₁ : 0 ≤ sobolevFactor 2 * m := mul_nonneg hs hm
  have h₂ : 0 ≤ (1 + sobolevFactor 2) * m := mul_nonneg (by linarith) hm
  have h₃ : 0 ≤ P.L * m := mul_nonneg (by linarith) hm
  refine (add_le_ofReal (by positivity) h₃ (add_le_ofReal (by positivity) h₂ (add_le_ofReal
    (by positivity) h₁ (add_le_ofReal (by positivity) hm (add_le_ofReal hm hm H.curvature
      H.d_spatial) (D.rate_leaf ht)) (D.temporal_six ht)) (D.spatial_norm ht hp))
        (D.gradient_norm ht (by norm_num))).trans_eq (congrArg ENNReal.ofReal ?_)
  ring

end Curvature.Optical.Lapse
