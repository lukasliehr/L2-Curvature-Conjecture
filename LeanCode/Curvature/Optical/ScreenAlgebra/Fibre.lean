import Curvature.Optical.ScreenAlgebra.Table
import Curvature.Bel.Null.Flux
import Curvature.Bel.Vacuum

/-!
# Curvature identities in an oriented null frame

For `st:mainresultpres:retained-null:algebra` evaluate the true
left dual, with its raised pair, in an adapted orthonormal basis.
The second and third vectors of the observer convention are the
two screen vectors. The incoming null vector is T−V.
-/

open Module
noncomputable section

namespace Curvature.Optical.ScreenAlgebra

open Bel (entries value entries_apply volume volume_frame volume_entry)
open Bel.Null (Index J axis beta betaBar rho sigma
  value_add0 value_add1 value_add2 value_add3 value_sub0 value_sub1 value_sub2)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V} {o : Orientation ℝ V Slot}

def epsilon (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot)
    (b : Basis Slot ℝ V) (c a : Index) :=
  volume L o ![b 0,b 3,axis b c,axis b a]

theorem orientation (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : volume L o ![b 0,b 3,axis b 0,axis b 1] = 1) : b.orientation = o := by
  have hd : b.det ![b 0,b 3,axis b 0,axis b 1] = 1 := by
    rw [← volume_frame hb (rfl : b.orientation = b.orientation)]
    rw [axis,axis,volume_entry hb rfl]
    exact (area 0 1).trans rfl
  have h := (volume L o).eq_smul_basis_det b
  rw [h,AlternatingMap.smul_apply,hd,smul_eq_mul,mul_one] at ho
  let c := b.adjustToOrientation o
  have hc : c.orientation = o := b.orientation_adjustToOrientation o
  rw [Bel.volume_eq L hc,Bel.volumeIn,AlternatingMap.smul_apply,smul_eq_mul] at ho
  have hp := pos_of_mul_pos_right (ho.symm ▸ zero_lt_one : 0 <
    Real.sqrt |(LinearMap.BilinForm.toMatrix c L.toLinearMap).det| * c.det b) (Real.sqrt_nonneg _)
  exact ((c.orientation_eq_iff_det_pos b).mpr hp).symm.trans hc

theorem epsilon_eq (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) (c a : Index) : epsilon L o b c a = J c a := by
  rw [epsilon,axis,axis,volume_entry hb ho]
  exact area c a

variable [FiniteDimensional ℝ V] {F : Tensor V 0 4}

theorem sigma_eq (h : Bel.IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) : sigma b F L o = WeylArray.H (entries b F) 2 2 := by
  rw [sigma,Bel.Null.rho_eq b (h.dual hb ho).toPairSkew,Bel.entries_leftDual hb ho,
    (h.entries hb).dual_blocks.1]

theorem last_pair (h : Bel.IsWeyl L F) (b : Basis Slot ℝ V) (c a : Index) :
    value F (axis b c) (axis b a) (Bel.Null.incoming b) (Bel.Null.outgoing b) =
      2 * entries b F (slot c) (slot a) 0 3 := by
  simp only [axis,slot,Bel.Null.incoming,Bel.Null.outgoing,entries_apply,value_sub2,value_add3,
    h.second_diag,h.second _ _ (b 3) (b 0)]
  ring

structure Identities (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot)
    (b : Basis Slot ℝ V) (F : Tensor V 0 4) : Prop where
  dual : ∀ c a, value F (axis b c) (axis b a) (Bel.Null.incoming b) (Bel.Null.outgoing b) =
    2 * epsilon L o b c a * sigma b F L o
  cross : ∀ a i, value F (Bel.Null.incoming b) (axis b a) (axis b i) (Bel.Null.outgoing b) =
    rho b F * delta a i - sigma b F L o * epsilon L o b a i
  beta : ∀ c a i, value F (axis b c) (axis b a) (axis b i) (Bel.Null.outgoing b) =
    delta a i * Bel.Null.beta b F c - delta c i * Bel.Null.beta b F a
  betaBar : ∀ c a i, value F (axis b c) (axis b a) (Bel.Null.incoming b) (axis b i) =
    delta a i * Bel.Null.betaBar b F c - delta c i * Bel.Null.betaBar b F a
  trace : ∀ a, ∑ c, value F (axis b c) (axis b a) (axis b c) (Bel.Null.incoming b) =
    Bel.Null.betaBar b F a

theorem identities (h : Bel.IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) : Identities L o b F := by
  obtain ⟨he,hA,hD,ha,hd⟩ := (h.entries hb).decomposition
  obtain ⟨hu,hv⟩ := Bel.Null.beta_table he h.toPairSkew
  have hi (c a i : Index) :
      value F (axis b c) (axis b a) (Bel.Null.incoming b) (axis b i) =
        delta a i * betaBar b F c - delta c i * betaBar b F a := by
    rw [axis,axis,axis,Bel.Null.incoming,value_sub2,← entries_apply,← entries_apply,hv,he]
    simp only [WeylArray.E_W,WeylArray.H_W]
    exact ScreenAlgebra.incoming hA hD c a i
  refine ⟨?_,?_,?_,hi,?_⟩
  · intro c a
    rw [last_pair h,epsilon_eq hb ho,sigma_eq h hb ho,he]
    simp only [WeylArray.H_W]
    rw [mul_assoc]
    exact congrArg ((2:ℝ) * ·) (first _ _ c a)
  · intro a i
    rw [epsilon_eq hb ho,sigma_eq h hb ho,Bel.Null.rho_eq b h.toPairSkew,axis,axis,
      Bel.Null.incoming,Bel.Null.outgoing,value_sub0,value_add3,value_add3,← entries_apply,← entries_apply,
      ← entries_apply,← entries_apply,he]
    simp only [WeylArray.E_W,WeylArray.H_W]
    exact mixed hA hD ha hd a i
  · intro c a i
    rw [axis,axis,axis,Bel.Null.outgoing,value_add3,← entries_apply,← entries_apply,hu,he]
    simp only [WeylArray.E_W,WeylArray.H_W]
    exact ScreenAlgebra.outgoing hA hD c a i
  · intro a
    simp_rw [fun c => h.second (axis b c) (axis b a) (axis b c) (Bel.Null.incoming b),hi]
    simp [delta,two_mul]

end Curvature.Optical.ScreenAlgebra
