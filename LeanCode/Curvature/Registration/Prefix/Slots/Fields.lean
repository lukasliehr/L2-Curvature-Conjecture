import Curvature.Terminal.Bounds.Orders
import Curvature.Connection.Cartan
import Curvature.Cartan.Decomposition

/-!
# Scalar operations on every terminal reference

For `jet:slot`, carry out the algebra simultaneously on every terminal
reference. An identity in this function space has numerical coefficients
independent of the point, the frame, the development and the member.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Slots

open Curvature.Terminal
open Connection (Mat)
local notation "A₄" => 𝓡∂ 4
universe u


abbrev Field := (R : UnitSlab.{u} true) → R.M → ℝ

def d (i : Slot) (f : Field.{u}) : Field.{u} :=
  fun R => Connection.D A₄ (R.C.e i) (f R)

def Smooth (f : Field.{u}) := ∀ R, SmoothScalar A₄ (f R)

variable {f g : Field.{u}} {m n : ℕ}

theorem smooth_zero : Smooth (0 : Field.{u}) := fun _ => SmoothScalar.constant _

theorem Smooth.add (h : Smooth f) (k : Smooth g) : Smooth (f+g) := fun R => (h R).add (k R)
theorem Smooth.sub (h : Smooth f) (k : Smooth g) : Smooth (f-g) := fun R => (h R).sub (k R)
theorem Smooth.neg (h : Smooth f) : Smooth (-f) := fun R => (h R).neg
theorem Smooth.smul (a : ℝ) (h : Smooth f) : Smooth (a • f) :=
  fun R => (SmoothScalar.constant a).mul (h R)
theorem Smooth.mul (h : Smooth f) (k : Smooth g) : Smooth (f*g) :=
  fun R => (h R).mul (k R)
theorem Smooth.d (h : Smooth f) (a : Slot) : Smooth (d a f) :=
  fun R => (h R).directional (R.C.smooth a)

theorem Smooth.sum {ι : Type*} [Fintype ι] {F : ι → Field.{u}}
    (h : ∀ i, Smooth (F i)) : Smooth (∑ i, F i) := by
  intro R
  rw [Finset.sum_apply]
  have he : (∑ i, F i R) = fun p => ∑ i, F i R p := funext fun _ => Finset.sum_apply ..
  rw [he]
  exact SmoothScalar.sum _ fun i => h i R

theorem d_add (a : Slot) (h : Smooth f) (k : Smooth g) :
    d a (f+g) = d a f + d a g := by
  funext R p
  change mvfderiv A₄ (fun q => f R q + g R q) p _ = _
  rw [mvfderiv_fun_add ((h R).mdifferentiable p) ((k R).mdifferentiable p)]
  rfl

theorem d_sub (a : Slot) (h : Smooth f) (k : Smooth g) :
    d a (f-g) = d a f - d a g := by
  funext R p
  change mvfderiv A₄ (fun q => f R q - g R q) p _ = _
  rw [mvfderiv_fun_sub ((h R).mdifferentiable p) ((k R).mdifferentiable p)]
  rfl

theorem d_mul (a : Slot) (h : Smooth f) (k : Smooth g) :
    d a (f*g) = d a f * g + f * d a g := by
  funext R p
  change mvfderiv A₄ (fun q => f R q * g R q) p (R.C.e a p) =
    mvfderiv A₄ (f R) p (R.C.e a p) * g R p + f R p * mvfderiv A₄ (g R) p (R.C.e a p)
  rw [mvfderiv_fun_mul ((h R).mdifferentiable p) ((k R).mdifferentiable p),
    add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  ring

@[simp] theorem d_zero (a : Slot) : d a (0 : Field.{u}) = 0 := by
  funext R p
  change mvfderiv A₄ (fun _ : R.M => (0:ℝ)) p (R.C.e a p) = 0
  rw [mvfderiv_const,zero_apply]

theorem d_smul (a : Slot) (c : ℝ) (h : Smooth f) :
    d a (c • f) = c • d a f := by
  let k : Field.{u} := fun _ _ => c
  have hh : Smooth k := fun _ => SmoothScalar.constant c
  have he : d a k = 0 := by
    funext R p
    change mvfderiv A₄ (fun _ : R.M => c) p (R.C.e a p) = 0
    rw [mvfderiv_const,zero_apply]
  change d a (k * f) = k * d a f
  rw [d_mul a hh h,he,zero_mul,zero_add]

theorem d_sum (a : Slot) {ι : Type*} [Fintype ι] {F : ι → Field.{u}}
    (h : ∀ i, Smooth (F i)) :
    d a (∑ i, F i) = ∑ i, d a (F i) := by
  classical
  have hh : ∀ S : Finset ι, Smooth (∑ i ∈ S, F i) ∧
      d a (∑ i ∈ S, F i) = ∑ i ∈ S, d a (F i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,d_zero]; exact ⟨smooth_zero,trivial⟩
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,d_add _ (h i) ih.1,ih.2]
      exact ⟨(h i).add ih.1,rfl⟩
  exact (hh _).2

def A (w : Word n) (i j k : Slot) : Field.{u} :=
  fun R p => Orders.ordered R n R.C.A (w,i) p j k

def TA (w : Word n) (i : Spatial) (j k : Slot) : Field.{u} :=
  fun R p => Orders.ordered R n (R.dt R.C.spatialA) (w,i) p j k

def B (w : Word n) (i : Spatial) (j k : Slot) : Field.{u} :=
  fun R => Orders.entry R n w i j k

abbrev coeff (i j k : Slot) : Field.{u} := A Fin.elim0 i j k

def cons (i : Spatial) (w : Word n) : Word (n+1) := Fin.cons i w

theorem A_succ (w : Word n) (i : Spatial) (a b c : Slot) :
    A.{u} (cons i w) a b c = d i.succ (A w a b c) := by
  funext R p
  rw [A,Orders.ordered_succ]
  simp only [cons,Fin.cons_zero,Fin.tail_cons]
  rfl

theorem TA_succ (w : Word n) (i a : Spatial) (b c : Slot) :
    TA.{u} (cons i w) a b c = d i.succ (TA w a b c) := by
  funext R p
  rw [TA,Orders.ordered_succ]
  simp only [cons,Fin.cons_zero,Fin.tail_cons]
  rfl

theorem B_succ (w : Word n) (i a : Spatial) (b c : Slot) :
    B.{u} (cons i w) a b c = d i.succ (B w a b c) := by
  funext R p
  rw [B,Orders.entry,Orders.ordered_succ]
  simp only [cons,Fin.cons_zero,Fin.tail_cons]
  rfl

theorem A_smooth (w : Word n) (a b c : Slot) : Smooth (A.{u} w a b c) := by
  induction n with
  | zero => exact fun R => R.C.smooth_A a b c
  | succ n ih =>
    rw [show w = cons (w 0) (Fin.tail w) from (Fin.cons_self_tail _).symm,A_succ]
    exact (ih _).d _

theorem TA_smooth (w : Word n) (a : Spatial) (b c : Slot) : Smooth (TA.{u} w a b c) := by
  induction n with
  | zero => exact fun R => (R.C.smooth_A a.succ b c).directional (R.C.smooth 0)
  | succ n ih =>
    rw [show w = cons (w 0) (Fin.tail w) from (Fin.cons_self_tail _).symm,TA_succ]
    exact (ih _).d _

theorem B_smooth (w : Word n) (a : Spatial) (b c : Slot) : Smooth (B.{u} w a b c) := by
  induction n with
  | zero => exact fun R => R.potential.smooth a b c
  | succ n ih =>
    rw [show w = cons (w 0) (Fin.tail w) from (Fin.cons_self_tail _).symm,B_succ]
    exact (ih _).d _

end Curvature.Registration.Prefix.Slots
