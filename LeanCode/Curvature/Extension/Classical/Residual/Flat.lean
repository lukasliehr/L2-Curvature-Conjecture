import Curvature.Extension.Classical.Residual.Formula

/-!
# Contraction of the linear Christoffel symbols

The two Laplacian terms agree after interchanging finite sums. The
cancellation in the contracted Christoffel symbol uses symmetry of the
metric perturbation. These are equalities in the source Hilbert spaces.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Residual

attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 550000

def flatConnection (a i j : Spatial) (y : Input) : T ℝ := (1/2:ℝ) • lower a i j y

def flatRicci (l j : Spatial) (y : Input) : Z ℝ :=
  ∑ i, (dT ℝ i (flatConnection i j l y) - dT ℝ j (flatConnection i i l y))

theorem δ_sum {E : Type*} [AddCommGroup E] [Module ℝ E] (i : Spatial) (u : Spatial → E) :
    (∑ j, δ i j • u j) = u i := by
  rw [Finset.sum_eq_single i]
  · simp [δ_eq]
  · exact fun j _ hj => by rw [δ_eq, if_neg (Ne.symm hj), zero_smul]
  · simp

theorem entry_symm (i j : Spatial) : entry i j = entry j i := by
  ext u
  exact u.property i j

theorem ddh (i j a b : Spatial) (y : Input) :
    dT ℝ i (dh j a b y) = weakEntryA (entry a b) i j (h y) := by
  unfold dh hEntry mapA
  rw [dA_mapField, dT_mapField]
  rfl

theorem flat_first (i j : Spatial) (y : Input) :
    dT ℝ i (flatConnection i j j y) =
      (1/2:ℝ) • (weakEntryA (entry i j) i j (h y) + weakEntryA (entry i j) i j (h y) -
        weakEntryA (entry j j) i i (h y)) := by
  simp only [flatConnection, lower, map_smul, map_sub, map_add, ddh, entry_symm j i]

theorem flat_second (i j : Spatial) (y : Input) :
    dT ℝ j (flatConnection i i j y) =
      (1/2:ℝ) • weakEntryA (entry i i) j j (h y) := by
  simp only [flatConnection, lower, map_smul, map_sub, map_add, ddh, entry_symm j i,
    add_sub_cancel_left]

private theorem contracted {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M D : Spatial → Spatial → E) :
    (∑ j, ∑ i, ((1/2:ℝ) • (M i j + M i j - D i j) - (1/2:ℝ) • D j i)) =
      ∑ i, ∑ j, (M i j - D i j) := by
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [Finset.sum_comm (f := fun i j => D j i)]
  module

theorem flat_scalar (y : Input) :
    (∑ j, flatRicci j j y) = scalarLinear (h y) := by
  simp only [flatRicci, flat_first, flat_second, scalarLinear, sum_apply, sub_apply]
  exact contracted (fun i j => weakEntryA (entry i j) i j (h y))
    (fun i j => weakEntryA (entry j j) i i (h y))

theorem flat_vector (j : Spatial) (y : Input) :
    (∑ i, dT ℝ i (wEntry i j y)) = vectorLinear j (W y) := by
  rw [vectorLinear, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact dT_mapField (entry i j) i (W y)

theorem h_correction {y : Input} (hy : y.snd = 0) : h y = y.fst.val.fst := by
  rw [h_apply, hy]
  exact zero_add _

theorem W_correction {y : Input} (hy : y.snd = 0) : W y = y.fst.val.snd := by
  rw [W_apply, hy]
  exact zero_add _

theorem trace_correction {y : Input} (hy : y.snd = 0) : mapT traceSym (W y) = 0 := by
  rw [W_correction hy]
  exact y.fst.property

end Curvature.Extension.Classical.Residual
