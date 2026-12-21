import Curvature.ScalarRegion.Energy.Current.Coordinates

/-!
# Scalar energy density and the projected section derivative

For `st:fm187-1:cut-energy`, compute in the given frame. Subtracting the
spatial normal component gives the section norm and leaves just one
outgoing derivative. This argument works for an empty scalar array.
-/

open Filter Module Set
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion.Frame
open Bel

variable {R : CutData} (F : Frame R) {K : Type*} [Fintype K] (Z : Field R K)
    {p L : ChartPoint}

private theorem projection_square (n x : Spatial → ℝ) (hn : ∑ i, n i ^ 2 = 1) :
    (∑ i, projection n x i ^ 2) = (∑ i, x i ^ 2) - (∑ i, n i * x i)^2 := by
  let c := ∑ i, n i * x i
  have he (i) : projection n x i ^ 2 = x i ^ 2 - 2 * (n i * x i) * c + n i ^ 2 * c^2 := by
    change (x i - n i * c) ^ 2 = _
    ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,hn,
    ← Finset.mul_sum,c]
  ring

theorem entry_unit (hp : p ∈ R.O) (hnull : R.g p L L = 0)
    (hnormalized : R.g p L (R.T p) = -1) :
    ∑ i, F.entry p L i ^ 2 = 1 := by
  have ho : R.g p (L - R.T p) (R.T p) = 0 := by
    rw [map_sub,sub_apply,hnormalized,R.unit p hp,sub_self]
  have hN : R.g p (L - R.T p) (L - R.T p) = 1 := by
    rw [map_sub (R.g p _),ho,map_sub,sub_apply,hnull,R.symm hp (R.T p),hnormalized]
    norm_num
  have he := (F.ortho p hp).ortho.squared (L - R.T p)
  rw [Observer.form_apply,Fin.sum_univ_succ] at he
  simpa only [entry,ContinuousLinearMap.toBilinForm_apply,F.coord hp,F.first p hp,WeylArray.sign_succ,
    ho,hN,mul_zero,one_mul,zero_pow (by decide : 2 ≠ 0),zero_add,add_zero] using he.symm

theorem entry_eval (hp : p ∈ R.O) (hnormalized : R.g p L (R.T p) = -1) (A : row) :
    A L = A (R.T p) + ∑ i : Spatial, F.entry p L i * A (F.e p i.succ) := by
  have ho : R.g p (L - R.T p) (R.T p) = 0 := by
    rw [map_sub,sub_apply,hnormalized,R.unit p hp,sub_self]
  have hh := F.eval hp A (L - R.T p)
  rw [map_sub,ho,neg_zero,zero_mul,zero_add] at hh
  change _ = A (R.T p) + ∑ i : Spatial, R.g p (L - R.T p) (F.e p i.succ) * A (F.e p i.succ)
  rw [← hh,add_sub_cancel]

private theorem tangent (hp : p ∈ R.O) (A : row) :
    A ((R.g p).inverse A) + A (R.T p)^2 =
      ∑ i : Spatial, A (F.e p i.succ)^2 := by
  have hh := tangent_sum (R.invertible hp) A (F.ortho p hp)
  rw [F.first p hp] at hh
  exact hh

theorem top_energy (hp : p ∈ R.O) :
    2 * Z.P .energy p (R.T p) =
      ∑ m, (Z.d m p (R.T p)^2 + ∑ i : Spatial, Z.d m p (F.e p i.succ)^2) := by
  change 2 * Z.Q p (R.T p) (R.T p) = _
  rw [Z.Q_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [stress_eval,R.unit p hp,← F.tangent hp]
  ring

theorem null_energy (hp : p ∈ R.O) (hnull : R.g p L L = 0)
    (hnormalized : R.g p L (R.T p) = -1) :
    2 * Z.P .energy p L = ∑ m, (Z.d m p L ^ 2 +
      ∑ i : Spatial, projection (F.entry p L) (fun j => Z.d m p (F.e p j.succ)) i ^ 2) := by
  change 2 * Z.Q p (R.T p) L = _
  rw [Z.Q_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [stress_eval,R.symm hp (R.T p) L,hnormalized,
    projection_square _ _ (F.entry_unit hp hnull hnormalized),← F.tangent hp,
    F.entry_eval hp hnormalized (Z.d m p)]
  ring

end Curvature.ScalarRegion.Frame
