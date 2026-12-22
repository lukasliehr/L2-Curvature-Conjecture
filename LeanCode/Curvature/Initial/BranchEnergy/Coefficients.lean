import Curvature.Initial.BranchEnergy.Jets

/-!
# Square sums for the planar coefficient

The matrix Lᵖ sizes use the pointwise Hilbert length. The
half-order derivative size is the square sum of the eight
component Fourier norms. These are allowed to be infinite until
the smallness hypothesis is invoked.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.BranchEnergy
open PlanarHeat (I)
open Parabolic.Graph (Plane)
open ForcedStrip.Norms (size)
open Horizontal.FourierDerivative (part)
open PlanarMultipliers (Field Second secondCost)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000

abbrev MatrixField := Fin 2 → RowField

def matrixLength (K : MatrixField) (s : ℝ) (y : Plane) :=
  squareSum fun ij : Fin 2 × Fin 2 => ‖K ij.1 ij.2 s y‖

def gradientSize (K : MatrixField) (s : ℝ) : ℝ≥0∞ :=
  (∑ ijk : Fin 2 × Fin 2 × Fin 2,
    size (1/2) (part ijk.2.2 (K ijk.1 ijk.2.1 s)) ^ 2) ^ (1/2:ℝ)

def sigma (r : ℝ) (K dK : MatrixField) : ℝ≥0∞ :=
  ⨆ t ∈ I r, eLpNorm (matrixLength K t) ⊤ volume + gradientSize K t +
    eLpNorm (matrixLength dK t) 4 volume

theorem entry_norm (K : MatrixField) (s : ℝ) (i j : Fin 2) (p : ℝ≥0∞) :
    eLpNorm (K i j s) p volume ≤ eLpNorm (matrixLength K s) p volume := by
  refine eLpNorm_mono fun y => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ matrixLength K s y from Real.sqrt_nonneg _)]
  exact entry_le (fun ij : Fin 2 × Fin 2 => ‖K ij.1 ij.2 s y‖) (i,j)

theorem partial_size (K : MatrixField) (s : ℝ) (i j k : Fin 2) :
    size (1/2) (part k (K i j s)) ≤ gradientSize K s := by
  let a := fun ijk : Fin 2 × Fin 2 × Fin 2 =>
    size (1/2) (part ijk.2.2 (K ijk.1 ijk.2.1 s))
  have he : a (i,j,k)^2 ≤ ∑ l, a l ^ 2 :=
    Finset.single_le_sum (f := fun l => a l ^ 2) (fun _ _ => zero_le) (Finset.mem_univ _)
  have he' := ENNReal.rpow_le_rpow he (by norm_num : (0:ℝ) ≤ 1/2)
  rw [show (1 / 2 : ℝ) = (↑(2 : ℕ))⁻¹ by norm_num,
    ENNReal.pow_rpow_inv_natCast (by decide : (2:ℕ) ≠ 0)] at he'
  simpa only [a,gradientSize,one_div,Nat.cast_ofNat] using! he'

structure Coefficients (r : ℝ) (K dK : MatrixField) (σ : ℝ) : Prop where
  nonneg : 0 ≤ σ
  smooth : ∀ i j t, t ∈ I r → ContDiff ℝ ∞ (K i j t)
  measurable : ∀ i j t, t ∈ I r → AEStronglyMeasurable (dK i j t) volume
  jet : ∀ i j, Rate (K i j) (dK i j) r
  value : ∀ i j t, t ∈ I r → eLpNorm (K i j t) ⊤ volume ≤ ENNReal.ofReal σ
  derivative : ∀ i j k t, t ∈ I r →
    size (1/2) (part k (K i j t)) ≤ ENNReal.ofReal σ
  rate : ∀ i j t, t ∈ I r → eLpNorm (dK i j t) 4 volume ≤ ENNReal.ofReal σ

namespace Coefficients
variable {r σ : ℝ} {K dK : MatrixField}

theorem of_sigma (hn : 0 ≤ σ)
    (hs : ∀ i j t, t ∈ I r → ContDiff ℝ ∞ (K i j t))
    (hm : ∀ i j t, t ∈ I r → AEStronglyMeasurable (dK i j t) volume)
    (hd : ∀ i j, Rate (K i j) (dK i j) r)
    (hb : sigma r K dK ≤ ENNReal.ofReal σ) : Coefficients r K dK σ := by
  have he (t : ℝ) (ht : t ∈ I r) : eLpNorm (matrixLength K t) ⊤ volume + gradientSize K t +
      eLpNorm (matrixLength dK t) 4 volume ≤ ENNReal.ofReal σ :=
    (le_iSup_of_le t (le_iSup_of_le ht le_rfl) : _ ≤ sigma r K dK).trans hb
  refine ⟨hn,hs,hm,hd,fun i j t ht => ?_,fun i j k t ht => ?_,fun i j t ht => ?_⟩
  · exact (entry_norm K t i j ⊤).trans ((le_self_add.trans le_self_add).trans (he t ht))
  · exact (partial_size K t i j k).trans ((le_add_self.trans le_self_add).trans (he t ht))
  exact (entry_norm dK t i j 4).trans (le_add_self.trans (he t ht))

variable (h : Coefficients r K dK σ)
include h

theorem second (i j : Fin 2) {s : ℝ} (hs : s ∈ I r) : Second (K i j s) :=
  ⟨h.smooth i j s hs,⟨(h.smooth i j s hs).continuous.aestronglyMeasurable,
    (h.value i j s hs).trans_lt ENNReal.ofReal_lt_top⟩,
    fun k => ((h.derivative i j k s hs).trans_lt ENNReal.ofReal_lt_top).ne⟩

theorem rate_mem (i j : Fin 2) {s : ℝ} (hs : s ∈ I r) : MemLp (dK i j s) 4 volume :=
  ⟨h.measurable i j s hs,(h.rate i j s hs).trans_lt ENNReal.ofReal_lt_top⟩

theorem rate_le (i j : Fin 2) {s : ℝ} (hs : s ∈ I r) : lpNorm (dK i j s) 4 volume ≤ σ := by
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.rate i j s hs)
  rwa [toReal_eLpNorm (h.measurable i j s hs),ENNReal.toReal_ofReal h.nonneg] at he

theorem cost_le (i j : Fin 2) {s : ℝ} (hs : s ∈ I r) : secondCost (K i j s) ≤ 3 * σ := by
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.value i j s hs)
  rw [toReal_eLpNorm (h.second i j hs).bounded.1,ENNReal.toReal_ofReal h.nonneg] at he
  have hh (k) := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.derivative i j k s hs)
  simp only [ENNReal.toReal_ofReal h.nonneg] at hh
  rw [secondCost,Fin.sum_univ_two]
  linarith only [he,hh 0,hh 1]

end Coefficients
end Curvature.Initial.BranchEnergy
