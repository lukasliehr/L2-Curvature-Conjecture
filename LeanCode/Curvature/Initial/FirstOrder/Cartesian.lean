import Curvature.Initial.FirstOrder.Budget

/-!
# Cartesian first-order norm on the interior

For `st:fd067-1:graph-first-order`, use one squared norm per
real component and per first weak derivative. The derivatives
of the smooth representative are weak derivatives on this open set.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.FirstOrder
open Parabolic.Graph (Field Ambient Label)
open Sobolev (axis HasWeakDeriv)
open Continuity (region)
open SpatialBounds (partialLength)

variable {ι : Type*} [Fintype ι]

def interiorSet (b : ℝ) (f : Label → ℝ) : Opens Ambient :=
  ⟨interior (region b f),isOpen_interior⟩

def rowSq (b : ℝ) (f : Label → ℝ) (U : Ambient → ℝ) :=
  let μ := volume.restrict (interior (region b f))
  eLpNorm U 2 μ ^ 2 + ∑ j : Fin 3, eLpNorm (fun x => fderiv ℝ U x (axis j)) 2 μ ^ 2

def Bx (b : ℝ) (f : Label → ℝ) (T : ι → Ambient → ℝ) :=
  (∑ i, rowSq b f (T i)) ^ (1/2:ℝ)

def cartesianCost (m : ℕ) (C K : ℝ) : ℝ≥0∞ := (1+m) * 2 * componentCost C K

theorem cartesianCost_finite (m : ℕ) (C K : ℝ) : cartesianCost m C K < ⊤ := by
  unfold cartesianCost
  have hh := componentCost_finite C K
  finiteness

variable {b C K : ℝ} {g : Field} {f dt : Label → ℝ}
    {T : ι → Ambient → ℝ} {u v : Ambient → ℝ}
    (h : GraphMeasures.Data b g f dt) (c : Components b g f T u v K)
    (hG : eLpNorm (partialLength g) 4 volume ≤ ENNReal.ofReal (Metric.metricCost C))

include c in
theorem weak (i : ι) (j : Fin 3) :
    HasWeakDeriv volume (interiorSet b f) [axis j] (T i)
      (fun x => fderiv ℝ (T i) x (axis j)) :=
  Sharp.classical_weak ((c.smooth i).mono interior_subset) j

include h c hG

theorem row (i : ι) :
    rowSq b f (T i) ≤ 4 * (componentCost C K * energy b g f u v)^2 := by
  let μ := volume.restrict (interior (region b f))
  let D := componentCost C K * energy b g f u v
  have he (j : Fin 3) : eLpNorm (fun x => fderiv ℝ (T i) x (axis j)) 2 μ ≤ D := by
    refine le_trans ?_ (derivatives h c hG i).2
    exact eLpNorm_mono fun x => by simpa using (fderiv ℝ (T i) x).le_opNorm (axis j)
  refine (add_le_add (ENNReal.pow_le_pow_left (n := 2) (values (C := C) h c i).2)
    (Finset.sum_le_sum (s := Finset.univ) fun j _ => ENNReal.pow_le_pow_left (n := 2)
      (he j))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold D
  ring

theorem cartesian :
    Bx b f T ≤ cartesianCost (Fintype.card ι) C K * energy b g f u v := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [Bx,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => row h c hG i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cartesianCost]
  have hm : (Fintype.card ι : ℝ≥0∞) ≤ (1 + (Fintype.card ι : ℝ≥0∞))^2 :=
    le_add_self.trans (by
      rw [sq]
      exact le_mul_of_one_le_left zero_le le_self_add)
  refine (mul_le_mul_left hm _).trans_eq ?_
  rw [mul_pow,mul_pow,mul_pow,mul_pow,show (2:ℝ≥0∞)^2 = 4 by norm_num]
  ac_rfl

end Curvature.Initial.FirstOrder
