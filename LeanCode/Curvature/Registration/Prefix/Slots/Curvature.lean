import Curvature.Registration.Prefix.Slots.Temporal
import Curvature.Registration.Prefix.Commute.Exchange
import Curvature.Registration.Prefix.Jets.Components

/-!
# Weyl slots and recovery of the undifferentiated curvature

In `jet:slot` a spatial first pair is given by the Cartan equation,
with the time component of the spatial bracket zero. Pair exchange
and the trace recover every other curvature component using only
spatial connection entries.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Slots

open Curvature.Terminal
open Connection (Mat)
local notation "A₄" => 𝓡∂ 4
universe u


open Commute (Jet block entries inverse)

def jets (R : UnitSlab true) (p : R.M) := entries R.C.metric.toSmoothMetric (R.C.frame p)

def w (l : List Slot) : Field.{u} := fun R p => jets R p l

theorem w_ofFn (R : UnitSlab true) {q : ℕ} (J : Fin (4+q) → Slot) :
    w (List.ofFn J) R = R.w q J := funext fun p =>
  Commute.entries_ofFn R.C.metric.toSmoothMetric (R.C.frame p) J

theorem w_smooth {l : List Slot} (hl : 4 ≤ l.length) : Smooth (w.{u} l) := by
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨J,rfl⟩ := Commute.word_eq hq
  intro R
  rw [w_ofFn]
  exact R.w_smooth q J

theorem inverse_eq (R : UnitSlab true) (p : R.M) :
    inverse R.g (R.C.frame p) = WeylArray.lorentz :=
  Bel.inverse_gram_eq (L := R.C.metric.flat p) (R.C.orthonormal p)

theorem vacuum (R : UnitSlab true) (p : R.M) :
    Commute.Vacuum WeylArray.lorentz (jets R p) := by
  rw [← inverse_eq R p]
  exact Commute.vacuum R.C.atlas R.C.metric.toSmoothMetric isOpen_univ
    (fun q _ => R.cartan.vacuum q) (mem_univ p) (R.C.frame p)

theorem weyl (R : UnitSlab true) (p : R.M) (l : List Slot) :
    WeylArray.IsWeyl (block (jets R p) l) := by
  have H := vacuum R p
  refine ⟨H.pairs l,fun a b c d => (Bel.cyclic_reorder (H.pairs l) a b c d).symm.trans
    (H.cycle l a b c d),?_⟩
  intro b d
  simpa [WeylArray.ricci,block,WeylArray.lorentz,Matrix.diagonal_apply,ite_mul]
    using H.ricci l b d

theorem exchange (l : List Slot) (a b c d : Slot) :
    w.{u} (l ++ [a,b,c,d]) = w (l ++ [c,d,a,b]) :=
  funext fun R => funext fun p => ((vacuum R p).pairs l).exchange a b c d

theorem skew (l : List Slot) (a b c d : Slot) :
    w.{u} (l ++ [a,b,c,d]) = -w (l ++ [b,a,c,d]) :=
  funext fun R => funext fun p => ((vacuum R p).pairs l).first a b c d

theorem cyclic (l : List Slot) (i a b c d : Slot) :
    w.{u} (l ++ [i,a,b,c,d]) = w (l ++ [a,i,b,c,d]) - w (l ++ [b,i,a,c,d]) :=
  funext fun R => funext fun p => (vacuum R p).differential l i a b c d

theorem time_pair (l : List Slot) (b d : Slot) :
    w.{u} (l ++ [0,b,0,d]) = ∑ i : Spatial, w (l ++ [i.succ,b,i.succ,d]) := by
  funext R p
  have h := (weyl R p l).trace b d
  rw [WeylArray.ricci,Fin.sum_univ_succ] at h
  simp only [WeylArray.sign_zero,WeylArray.sign_succ,neg_one_mul,one_mul] at h
  rw [Finset.sum_apply,Finset.sum_apply]
  exact (neg_add_eq_zero.mp h)

theorem time_div (l : List Slot) (b c d : Slot) :
    w.{u} (l ++ [0,0,b,c,d]) = ∑ i : Spatial, w (l ++ [i.succ,i.succ,b,c,d]) := by
  funext R p
  have h := (vacuum R p).divergence l b c d
  simp [WeylArray.lorentz,Matrix.diagonal_apply,ite_mul] at h
  rw [Fin.sum_univ_succ] at h
  simp only [WeylArray.sign_zero,WeylArray.sign_succ,neg_one_mul,one_mul] at h
  rw [Finset.sum_apply,Finset.sum_apply]
  exact (neg_add_eq_zero.mp h)

theorem cartan_spatial (i j : Spatial) (a b : Slot) :
    w.{u} [i.succ,j.succ,a,b] = Connection.sign a •
      (d i.succ (coeff j.succ a b) - d j.succ (coeff i.succ a b) -
        (∑ k : Spatial, (coeff i.succ k.succ j.succ - coeff j.succ k.succ i.succ) *
          coeff k.succ a b) +
        ((∑ k, coeff i.succ a k * coeff j.succ k b) -
         (∑ k, coeff j.succ a k * coeff i.succ k b))) := by
  funext R p
  change entries R.C.metric.toSmoothMetric (R.C.frame p) _ = _
  rw [Commute.four]
  change R.C.metric.four p (R.C.e i.succ p) (R.C.e j.succ p) (R.C.e a p) (R.C.e b p) = _
  rw [R.C.four_eq_F,R.C.cartan_frame,Fin.sum_univ_succ (f := fun l =>
    R.C.structureCoeff i.succ j.succ l p • R.C.A l p),
    (R.C.spatial_structure i j p).1,zero_smul,zero_add]
  simp only [R.C.structure_eq,Connection.lower,Connection.matrix,Connection.comm,
    Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.mul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    Finset.sum_apply,Pi.mul_apply]
  rfl

theorem spatial_coeff (i : Spatial) (a b : Slot) :
    Poly false 0 (coeff.{u} i.succ a b) :=
  .entry Fin.elim0 _ _ _ (.inr (Fin.succ_ne_zero i))

theorem spatial_curvature (i j : Spatial) (a b : Slot) :
    Poly false 1 (w.{u} [i.succ,j.succ,a,b]) := by
  rw [cartan_spatial]
  refine Poly.scale _ (((Poly.spatial (spatial_coeff ..) i).sub
    ((spatial_coeff ..).spatial j)).sub ?_ |>.add ?_)
  · exact Poly.sum fun _ =>
      ((spatial_coeff ..).sub (spatial_coeff ..)).mul (spatial_coeff ..)
  · exact (Poly.sum fun _ => (spatial_coeff ..).mul (spatial_coeff ..)).sub
      (Poly.sum fun _ => (spatial_coeff ..).mul (spatial_coeff ..))

theorem curvature (a b c e : Slot) : Poly false 1 (w.{u} [a,b,c,e]) := by
  have hz (x y : Slot) : w.{u} [0,0,x,y] = 0 := by
    funext R p
    exact ((vacuum R p).pairs []).first_diag 0 x y
  have h (x : Spatial) (y z : Slot) : Poly false 1 (w.{u} [0,x.succ,y,z]) := by
    cases y using Fin.cases with
    | zero =>
      rw [show w.{u} [0,x.succ,0,z] = _ from time_pair [] x.succ z]
      exact Poly.sum fun _ => spatial_curvature ..
    | succ y =>
      cases z using Fin.cases with
      | zero =>
        rw [show w.{u} [0,x.succ,y.succ,0] = -w [0,x.succ,0,y.succ] from
          funext fun R => funext fun p => ((vacuum R p).pairs []).second ..,
          show w.{u} [0,x.succ,0,y.succ] = _ from time_pair [] x.succ y.succ]
        exact (Poly.sum fun _ => spatial_curvature ..).neg
      | succ z =>
        rw [show w.{u} [0,x.succ,y.succ,z.succ] = _ from exchange [] 0 x.succ y.succ z.succ]
        exact spatial_curvature ..
  cases a using Fin.cases <;> cases b using Fin.cases
  · rw [hz]; exact .zero _
  · exact h ..
  · rw [show w.{u} [_,0,c,e] = _ from skew [] _ 0 c e]
    exact (h ..).neg
  · exact spatial_curvature ..

end Curvature.Registration.Prefix.Slots
