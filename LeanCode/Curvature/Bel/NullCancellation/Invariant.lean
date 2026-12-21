import Curvature.Bel.Causal.Vector

/-!
# An intrinsic bilinear form for the transverse rows

Lemma 19.15 (`sc:bel:null-cancellation`), Step 1. Take the metric
representative of the covector obtained by fixing the second, third
and fourth arguments. Its time component does not contribute to the
volume. This avoids any choice of spatial extension on a neighbourhood.
-/

open Module
noncomputable section

namespace Curvature.Bel.NullCancellation

open Tensor WeylArray

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The spatial array in the given frame. The direction need not be
a frame axis. -/
def transverse (P : Components) (n : Spatial → ℝ) : Block :=
  Matrix.of fun r i =>
    ∑ j : Spatial, ∑ m, epsilon j m r * n m * P j.succ i.succ 0 0

def projectSpace (L : V ≃ₗ[ℝ] Dual ℝ V) (T : V) : V →ₗ[ℝ] V :=
  LinearMap.id + (L T).smulRight T

variable [FiniteDimensional ℝ V]

def representative (L : V ≃ₗ[ℝ] Dual ℝ V) (T : V) (P : Tensor V 0 4) : V →ₗ[ℝ] V :=
  L.symm.toLinearMap ∘ₗ ((firstPair P T T).flip ∘ₗ projectSpace L T)

/-- In this order ε(Z,X,N,T) equals ε(T,Z,N,X). -/
def bilinear (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot)
    (T N : V) (P : Tensor V 0 4) : Tensor V 0 2 :=
  ofBilinear ((LinearMap.comp (firstPair (volumeTensor L o) N T) (representative L T P)).flip)

private theorem expand13 (b : Basis Slot ℝ V) (F : Tensor V 0 4) (X Y : V) (a d : Slot) :
    value F X (b a) Y (b d) = ∑ i, ∑ j, b.repr X i * (b.repr Y j * entries b F i a j d) := by
  let G := Tensor.WeightedContractions.permute flipPairs F
  have he (z t : V) : value F z (b a) t (b d) = firstPair G z (b a) t (b d) :=
    (value_permute flipPairs F t (b d) z (b a)).symm
  let R := (firstPair F Y (b d)).flip (b a)
  change R X = _
  conv_lhs => rw [← b.sum_repr X]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,← Finset.mul_sum]
  change b.repr X i * value F (b i) (b a) Y (b d) = _
  rw [he]
  let S := (firstPair G (b i) (b a)).flip (b d)
  change b.repr X i * S Y = _
  conv_lhs => rw [← b.sum_repr Y]
  rw [map_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul,smul_eq_mul,entries_apply,he]
  rfl

variable {L : V ≃ₗ[ℝ] Dual ℝ V} {o : Orientation ℝ V Slot} {b : Basis Slot ℝ V}

private theorem repr_space (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (P : Tensor V 0 4) (i j : Spatial) :
    b.repr (representative L (b 0) P (b i.succ)) j.succ = entries b P j.succ i.succ 0 0 := by
  rw [← hb.ortho.coord,Observer.form_apply,hb j.succ 0,if_neg (Fin.succ_ne_zero j),
    mul_zero,add_zero]
  have hp : projectSpace L (b 0) (b i.succ) = b i.succ := by
    have hh : L (b 0) (b i.succ) = 0 := (hb 0 i.succ).trans (if_neg (Ne.symm (Fin.succ_ne_zero i)))
    simp [projectSpace,hh]
  change L (L.symm ((firstPair P (b 0) (b 0)).flip (projectSpace L (b 0) (b i.succ))))
    (b j.succ) = _
  rw [L.apply_symm_apply,hp,entries_apply]
  rfl

private theorem form_entry (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) (N : V) (P : Tensor V 0 4) (r i : Slot) :
    Maxwell.form b (bilinear L o (b 0) N P) r i =
      ∑ j, ∑ m, b.repr (representative L (b 0) P (b i)) j * (b.repr N m * epsilon4 j r m 0) := by
  rw [Maxwell.form_apply,bilinear,ofBilinear_apply]
  change value (volumeTensor L o) (representative L (b 0) P (b i)) (b r) N (b 0) = _
  rw [expand13,entries_volumeTensor hb ho]

theorem time_rows (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) (N : V) (P : Tensor V 0 4) (i : Slot) :
    Maxwell.form b (bilinear L o (b 0) N P) 0 i = 0 ∧
      Maxwell.form b (bilinear L o (b 0) N P) i 0 = 0 := by
  have hp : projectSpace L (b 0) (b 0) = 0 := by
    have hh : L (b 0) (b 0) = -1 := by exact (hb 0 0).trans (by simp)
    simp [projectSpace,hh]
  have hz : representative L (b 0) P (b 0) = 0 := by simp [representative,hp]
  have ht (a d : Slot) : epsilon4 a 0 d 0 = 0 := by
    rw [epsilon4_skew.reverse]
    cases a using Fin.cases <;> cases d using Fin.cases <;>
      simp [epsilon4_skew.first_diag,epsilon4_skew.second_diag]
  simp [form_entry hb ho,hz,ht]

theorem spatial_rows (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) (N : V) (P : Tensor V 0 4) (r i : Spatial) :
    Maxwell.form b (bilinear L o (b 0) N P) r.succ i.succ =
      transverse (entries b P) (spatialCoords b N) r i := by
  rw [form_entry hb ho,sum_slots]
  have ht (a : Slot) : epsilon4 0 r.succ a 0 = 0 := by
    rw [epsilon4_skew.second]
    cases a using Fin.cases <;> simp [epsilon4_skew.second_diag]
  simp only [ht,mul_zero,Finset.sum_const_zero,zero_add,transverse,Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_slots,epsilon4_skew.second_diag,mul_zero,mul_zero,zero_add,repr_space hb]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [epsilon4_time_last,epsilon_cyclic j r m,epsilon_swap r m,neg_neg,← epsilon_cyclic j m r,
    spatialCoords]
  ring

end Curvature.Bel.NullCancellation
