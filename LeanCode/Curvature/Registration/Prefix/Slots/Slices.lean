import Curvature.Registration.Prefix.Slots.Size

/-!
# Simultaneous coefficient bounds on almost every slice

For `jet:slot`, intersect the full-measure sets for the finite
ordered derivative lists. The constants stay outside the exceptional
set and cover both endpoints of the allowed order range.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal NNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup)
open Connection (Mat)
open Harmonic (X)
open Temporal (Model)
open Curvature.Terminal (Word)
open Prefix (errorDerivative)
open Prefix.Slots (onSlice residual TA)
universe u v w z a b

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow.{u,v,w,z} K v₀} {A : SignedReference.{a,b} s cStar Cext M η}
    (I : Family.Base W F A)


open Prefix.Jets (Majorants Coefficients)
open Prefix.Slots (Slice)

namespace Family.Base

variable {j n : ℕ} {D : ℕ → ℝ} {C₀ C L K₁ : ℝ}

theorem slice_estimates (hD : Majorants j D (F.C' * η) L) (hc : Coefficients I j D C₀ C)
    (hn : 1 ≤ n) (hj : n < j) (hL : L ≤ K₁) (hC : C ≤ K₁) :
    ∀ᵐ t ∂volume.restrict SpatialCap.times, Slice I.cap.R t (I.localVolume t) n D K₁ := by
  let R := I.cap.R
  have hd (m) (hm : m ≤ j) : 0 ≤ D m := I.size.1.le.trans (hD.lower _ hm)
  have he (m) (hm : m ≤ j) : ENNReal.ofReal (C * D m) ≤ ENNReal.ofReal (K₁ * D m) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (hd m hm))
  have hlo := ae_all_iff.mpr fun m => ae_all_iff.mpr fun h : m ≤ n =>
    I.ae_entries _ ((hc.A n hn hj m h).trans (he m (by omega)))
  have hhi := ae_all_iff.mpr fun m => ae_all_iff.mpr fun h : m+1 ≤ n =>
    I.ae_entries _ ((le_add_self.trans (hc.high n hn hj m (by omega))).trans (he (m+1) (by omega)))
  have ht := ae_all_iff.mpr fun m => ae_all_iff.mpr fun h : m+1 ≤ n =>
    I.ae_entries _ ((le_self_add.trans (hc.high n hn hj m (by omega))).trans (he (m+1) (by omega)))
  have herr := ae_all_iff.mpr fun m => ae_all_iff.mpr fun h : 1 ≤ m =>
    ae_all_iff.mpr fun h' : m ≤ n => ae_all_iff.mpr fun w : Word m =>
      ae_all_iff.mpr fun β : Slot => I.ae_entries _
        ((hc.error m h (by omega) w β).trans (he m (by omega)))
  filter_upwards [ae_restrict_mem (show MeasurableSet SpatialCap.times from measurableSet_Icc),
    hlo,hhi,ht,herr] with t htime ha hb hc' he'
  refine ⟨htime,fun m hm => hd m (by omega),?_,fun m hm w i k l => ha m hm (w,i) k l,
    fun m hm w i k l => hb m hm (w,i) k l,fun m hm w i k l => hc' m hm (w,i) k l,
    fun m h h' w β i k l => he' m h h' w β i k l⟩
  intro m k hmk
  have h := hD.product 2 (by decide) ![m,k] (by simp [Fin.sum_univ_two]; omega)
  simp only [Fin.prod_univ_two,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Nat.reduceSub,pow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right hD.positive.le I.size.2).trans hL) (hd _ (by omega)))

end Family.Base
end Curvature.Registration
