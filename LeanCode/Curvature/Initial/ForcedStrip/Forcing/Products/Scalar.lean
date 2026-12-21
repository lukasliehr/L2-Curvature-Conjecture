import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Derivative

/-!
# Scalar product rule for the seven terms of P

Lemma 49.16 (`st:initial-angular:r-forcing`). Keep the two occurrences
of the factor 2 on the k terms and isolate the derivative of q.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing.Products

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {x : Ambient} (hx : x ∈ F.inside w)

local notation "D" => F.nScalar g w
local notation "S" => F.S w

def value (L h A b q m B C E : ℝ) :=
  -h + 2 * L * A - L * b * q - L * m * h + 2 * B + 2 * C + 2 * E

def strong (L h A b q m L' h' A' b' m' B' C' E' : ℝ) :=
  -h' + 2 * L' * A + 2 * L * A' -
  (L' * b + L * b') * q - ((L' * m + L * m') * h + L * m * h') +
  2 * B' + 2 * C' + 2 * E'

include H hx

private theorem twice {f : Ambient → ℝ} (hf : DifferentiableWithinAt ℝ f S x) :
    D (fun y => 2 * f y) x = 2 * D f x := by
  rw [N_mul H hx (differentiableWithinAt_const (2:ℝ)) hf]
  have hz : D (fun _ => 2) x = 0 := by
    rw [F.nScalar_eq H.ambient.data.positive,fderivWithin_const_apply,zero_apply]
  rw [hz,zero_mul,zero_add]

theorem derivative {L h A b q m B C E : Ambient → ℝ}
    (hl : DifferentiableWithinAt ℝ L S x) (hh : DifferentiableWithinAt ℝ h S x)
    (ha : DifferentiableWithinAt ℝ A S x) (hb : DifferentiableWithinAt ℝ b S x)
    (hq : DifferentiableWithinAt ℝ q S x) (hm : DifferentiableWithinAt ℝ m S x)
    (hB : DifferentiableWithinAt ℝ B S x) (hC : DifferentiableWithinAt ℝ C S x)
    (hE : DifferentiableWithinAt ℝ E S x) :
    D (fun y => value (L y) (h y) (A y) (b y) (q y) (m y) (B y) (C y) (E y)) x =
      strong (L x) (h x) (A x) (b x) (q x) (m x) (D L x) (D h x) (D A x) (D b x)
        (D m x) (D B x) (D C x) (D E x) - L x * b x * D q x := by
  have two : DifferentiableWithinAt ℝ (fun _ : Ambient => (2 : ℝ)) S x :=
    differentiableWithinAt_const _
  have mul {f g : Ambient → ℝ} (hf : DifferentiableWithinAt ℝ f S x)
      (hg : DifferentiableWithinAt ℝ g S x) :
      DifferentiableWithinAt ℝ (fun y => f y * g y) S x := hf.mul hg
  have add {f g : Ambient → ℝ} (hf : DifferentiableWithinAt ℝ f S x)
      (hg : DifferentiableWithinAt ℝ g S x) :
      DifferentiableWithinAt ℝ (fun y => f y + g y) S x := hf.add hg
  have sub {f g : Ambient → ℝ} (hf : DifferentiableWithinAt ℝ f S x)
      (hg : DifferentiableWithinAt ℝ g S x) :
      DifferentiableWithinAt ℝ (fun y => f y - g y) S x := hf.sub hg
  have neg : DifferentiableWithinAt ℝ (fun y => -h y) S x := hh.neg
  have h₀ := add neg (mul (mul two hl) ha)
  have h₁ := sub h₀ (mul (mul hl hb) hq)
  have h₂ := sub h₁ (mul (mul hl hm) hh)
  have h₃ := add h₂ (mul two hB)
  have h₄ := add h₃ (mul two hC)
  have hn : D (fun y => -h y) x = -D h x := by
    simp only [F.nScalar_eq H.ambient.data.positive,fderivWithin_fun_neg (F.unique w x hx.1),
      neg_apply]
  unfold value strong
  rw [N_add H hx h₄ (mul two hE),N_add H hx h₃ (mul two hC),
    N_add H hx h₂ (mul two hB),N_sub H hx h₁ (mul (mul hl hm) hh),
    N_sub H hx h₀ (mul (mul hl hb) hq),N_add H hx neg (mul (mul two hl) ha),
    N_mul H hx (mul two hl) ha,N_mul H hx (mul hl hb) hq,N_mul H hx (mul hl hm) hh,
    N_mul H hx hl hb,N_mul H hx hl hm,twice H hx hl,twice H hx hB,
    twice H hx hC,twice H hx hE,hn]
  ring

end Curvature.Initial.ForcedStrip.Forcing.Products
