import Curvature.Geometry.RicciPolynomial.Basic

/-!
# Bidegree of each monomial in the Ricci expression

The certificate is generated from coordinate entries by the ring
operations. Sums and differences only join terms of the same bidegree,
and multiplying expressions adds their two degrees separately.
-/

open Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates

variable {d : ℕ}

inductive Bidegree {d : ℕ} : ℕ → ℕ → (Mat d → Jet d → ℝ) → Prop
  | matrix (i j : Fin d) : Bidegree 1 0 (fun B _ => B i j)
  | jet (i j k : Fin d) : Bidegree 0 1 (fun _ H => H i j k)
  | scale {m n} {f : Mat d → Jet d → ℝ} (a : ℝ) (hf : Bidegree m n f) :
      Bidegree m n (fun B H => a * f B H)
  | add {m n} {f g : Mat d → Jet d → ℝ} (hf : Bidegree m n f) (hg : Bidegree m n g) :
      Bidegree m n (fun B H => f B H + g B H)
  | sub {m n} {f g : Mat d → Jet d → ℝ} (hf : Bidegree m n f) (hg : Bidegree m n g) :
      Bidegree m n (fun B H => f B H - g B H)
  | sum {m n} {f : Fin d → Mat d → Jet d → ℝ} (hf : ∀ i, Bidegree m n (f i)) :
      Bidegree m n (fun B H => ∑ i, f i B H)
  | mul {m n r s} {f g : Mat d → Jet d → ℝ} (hf : Bidegree m n f) (hg : Bidegree r s g) :
      Bidegree (m+r) (n+s) (fun B H => f B H * g B H)

theorem Bidegree.homogeneous {m n : ℕ} {f : Mat d → Jet d → ℝ} (hf : Bidegree m n f)
    (a b : ℝ) (B : Mat d) (H : Jet d) :
    f (a • B) (b • H) = a ^ m * b ^ n * f B H := by
  induction hf with
  | matrix i j => simp [Matrix.smul_apply]
  | jet i j k => simp [Matrix.smul_apply]
  | scale c _ ih => dsimp only; rw [ih]; ring
  | add _ _ h₁ h₂ => dsimp only; rw [h₁, h₂, mul_add]
  | sub _ _ h₁ h₂ => dsimp only; rw [h₁, h₂, mul_sub]
  | sum _ ih => simp only [ih, Finset.mul_sum]
  | mul _ _ h₁ h₂ => dsimp only; rw [h₁, h₂, pow_add, pow_add]; ring

theorem D_degree (i a b : Fin d) : Bidegree 2 1 (fun B H => D B H i a b) := by
  simp_rw [D_apply]
  have he : Bidegree 2 1 (fun B H => (-1:ℝ) * (∑ e, ∑ c, B a c * H i c e * B e b)) :=
    .scale _ (.sum fun e => .sum fun c => .mul (.mul (.matrix a c) (.jet i c e)) (.matrix e b))
  simpa only [neg_one_mul] using he

theorem L_degree (i j l : Fin d) : Bidegree 0 1 (fun _ H => L H i j l) :=
  .sub (.add (.jet i j l) (.jet j i l)) (.jet l i j)

theorem G_degree (k i j : Fin d) : Bidegree 1 1 (fun B H => G B H k i j) :=
  .scale (1/2) (.sum fun l => .mul (.matrix k l) (L_degree i j l))

theorem firstD_degree (i j : Fin d) : Bidegree 2 2 (fun B H => firstD B H i j) :=
  .scale (1/2) (.sum fun k => .sum fun l => .mul (D_degree k k l) (L_degree i j l))

theorem traceProduct_degree (i j : Fin d) : Bidegree 2 2 (fun B H => traceProduct B H i j) :=
  .sum fun k => .sum fun a => .mul (G_degree k k a) (G_degree a i j)

theorem crossProduct_degree (i j : Fin d) : Bidegree 2 2 (fun B H => crossProduct B H i j) :=
  .sum fun k => .sum fun a => .mul (G_degree k j a) (G_degree a i k)

theorem gaugeD_degree (i j : Fin d) : Bidegree 2 2 (fun B H => gaugeD B H i j) :=
  .sum fun a => .sum fun b => .mul (D_degree i a b) (.jet a b j)

theorem Q_degree (i j : Fin d) : Bidegree 2 2 (fun B H => Q B H i j) :=
  .sub (.sub (.add (firstD_degree i j) (traceProduct_degree i j)) (crossProduct_degree i j))
    (.scale (1/2) (.add (gaugeD_degree i j) (gaugeD_degree j i)))

theorem Q_homogeneous (a b : ℝ) (B : Mat d) (H : Jet d) :
    Q (a • B) (b • H) = (a ^ 2 * b ^ 2) • Q B H := by
  apply Matrix.ext
  exact fun i j => (Q_degree i j).homogeneous a b B H

end Curvature.RicciCoordinates
