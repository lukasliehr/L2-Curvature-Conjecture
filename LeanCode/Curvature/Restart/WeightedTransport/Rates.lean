import Curvature.Restart.WeightedTransport.Bounds

/-!
# Uniform estimates for scalar functions and their first partials

The two weights specify the size of the function and of a
coordinate derivative. Products can have different weights in
the two slots of the differentiated product rule.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci grad hess gauge Q axis Bidegree)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency true

namespace Transport
variable {Λ M : ℝ}

def atPoint (f : (Sample Λ M) → X → ℝ) (z : (Sample Λ M)) := f z z.x

def atPart (p : Idx) (f : (Sample Λ M) → X → ℝ) (z : (Sample Λ M)) := part p (f z) z.x

structure Rate (a b : (Sample Λ M) → ℝ) (f : (Sample Λ M) → X → ℝ) : Prop where
  smooth : ∀ z, ContDiffOn ℝ ∞ (f z) (exterior z.R)
  val : Bound a (atPoint f)
  der : ∀ p, Bound b (atPart p f)

namespace Rate

variable {a b c d : (Sample Λ M) → ℝ} {f h : (Sample Λ M) → X → ℝ}

theorem diffAt (hf : Rate a b f) (p : Idx) (z : (Sample Λ M)) :
    Diff p z.x (f z) (atPart p f z) := Diff.of_smooth (hf.smooth z) z.inside p

theorem add (hf : Rate a b f) (hh : Rate a b h) :
    Rate a b (fun z y => f z y + h z y) :=
  ⟨fun z => (hf.smooth z).add (hh.smooth z),hf.val.add hh.val,fun p =>
    ((hf.der p).add (hh.der p)).congr fun z =>
      ((hf.diffAt p z).add (hh.diffAt p z)).2.symm⟩

theorem sub (hf : Rate a b f) (hh : Rate a b h) :
    Rate a b (fun z y => f z y - h z y) :=
  ⟨fun z => (hf.smooth z).sub (hh.smooth z),hf.val.sub hh.val,fun p =>
    ((hf.der p).sub (hh.der p)).congr fun z =>
      ((hf.diffAt p z).sub (hh.diffAt p z)).2.symm⟩

theorem scale (r : ℝ) (hf : Rate a b f) : Rate a b (fun z y => r * f z y) :=
  ⟨fun z => contDiffOn_const.mul (hf.smooth z),hf.val.scale r,fun p =>
    ((hf.der p).scale r).congr fun z => ((hf.diffAt p z).scale r).2.symm⟩

theorem sum {F : Idx → (Sample Λ M) → X → ℝ} (h : ∀ i, Rate a b (F i)) :
    Rate a b (fun z y => ∑ i, F i z y) :=
  ⟨fun z => ContDiffOn.sum fun i _ => (h i).smooth z,Bound.sum fun i => (h i).val,fun p =>
    (Bound.sum fun i => (h i).der p).congr fun z =>
      (Diff.sum fun i => (h i).diffAt p z).2.symm⟩

theorem mul {u v : (Sample Λ M) → ℝ} (hf : Rate a b f) (hh : Rate c d h)
    (hu : Bound u (fun z => a z * c z)) (hl : Bound v (fun z => b z * c z))
    (hr : Bound v (fun z => a z * d z)) : Rate u v (fun z y => f z y * h z y) :=
  ⟨fun z => (hf.smooth z).mul (hh.smooth z),hf.val.factor hh.val hu,fun p =>
    (((hf.der p).factor hh.val hl).add (hf.val.factor (hh.der p) hr)).congr
      fun z => ((hf.diffAt p z).mul (hh.diffAt p z)).2.symm⟩

theorem coeff (hf : Rate (fun _ : Sample Λ M => (1:ℝ)) U f) (hh : Rate (fun _ : Sample Λ M => (1:ℝ)) U h) :
    Rate (fun _ : Sample Λ M => (1:ℝ)) U (fun z y => f z y * h z y) :=
  hf.mul (u := fun _ => 1) (v := U) hh (self_one.left self_one) (self_first.right self_one) (self_one.left self_first)

theorem left (hf : Rate (fun _ : Sample Λ M => (1:ℝ)) U f) (hh : Rate U E h) :
    Rate U E (fun z y => f z y * h z y) :=
  hf.mul (u := U) (v := E) hh (self_one.left self_first) square_error (self_one.left self_error)

theorem right (hf : Rate U E f) (hh : Rate (fun _ : Sample Λ M => (1:ℝ)) U h) :
    Rate U E (fun z y => f z y * h z y) :=
  hf.mul (u := U) (v := E) hh (self_first.right self_one) (self_error.right self_one) square_error

theorem first (hf : Rate U E f) (hh : Rate U E h) :
    Rate U E (fun z y => f z y * h z y) :=
  hf.mul (u := U) (v := E) hh (self_first.right first_uniform) (self_error.right first_uniform)
    (first_uniform.left self_error)

theorem square (hf : Rate U E f) (hh : Rate U E h) :
    Rate E E (fun z y => f z y * h z y) :=
  hf.mul (u := E) (v := E) hh square_error (self_error.right first_uniform) (first_uniform.left self_error)

end Rate

end Transport
end Curvature.Restart.Exterior
