import Curvature.Harmonic.Exterior.Orders.Coordinates
import Curvature.Harmonic.Exterior.Orders.Majorant
import Curvature.Harmonic.Exterior.Orders.Integral

/-!
# Scalar equations with one intrinsic source bound

Realize the formal expressions on the specified exterior chart.
Both systems use the same coefficient bound and the same finite
list. The source accounts for the factor two on the Ricci equation.

See `st:a3-harmonic-order:coordinates`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart.Orders

open Calculus.ProductDerivative (Index Field Word Component Factor Term Expression Data
  HasExpansion coefficient step ordered total)
open RicciCoordinates (Mat part axis grad)


open Weighted (exterior vol)

def ErrorBound (n : ℕ) (A : ℝ) (L : Terms) (C : ℝ) : Prop :=
  ∀ u ∈ errorSet n, ∀ {O G J x},
    Data O G J → x ∈ O → Box G x A → |u G J x| ≤ C * cost L G J x

def System (G J : Field) (q : ℕ) (r A P : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ q → ∀ t : ℝ, r < t → ∀ L C, ErrorBound n A L C →
    ∃ v : X → ℝ, MemLp v 2 (vol (exterior t)) ∧ eLpNorm v 2 (vol (exterior t)) ≤ ENNReal.ofReal P ∧
      ∀ D ≥ C, Equations G J n t D L v

def sourceBound (q : ℕ) (Λ p : ℝ) : ℝ := 2 * Λ ^ (((q:ℝ)+2)/2 + 3/4) * p

variable (D : MaximalData) {r Λ : ℝ} (c : ExteriorChart D.metric r Λ) {x : X}

theorem second_regular :
    Tensor.RegularOn basis ∞ (Tensor.ofFormField D.k) c.y.source :=
  fun χ hχ i j => (D.k_regular χ hχ i j).mono (fun _ hz => ⟨hz.1,mem_univ _⟩)

theorem inverse_box (hx : x ∈ c.y.target) : Box c.G x (Real.sqrt 3 * Λ) :=
  fun i j => (RicciCoordinates.entry_le (c.a x) i j).trans
    ((MatrixBounds.frobenius_le _).trans
      (mul_le_mul_of_nonneg_left (c.inv_bound hx) (Real.sqrt_nonneg _)))

private theorem split_estimate {a b d C D t : ℝ}
    (h : |a| ≤ |d|) (he : |a-b| ≤ C*t) (hD : C ≤ D) (ht : 0 ≤ t) :
    |b| ≤ |d| + D*t := by
  have hh : |b| ≤ |a| + |a-b| := by
    simpa only [sub_sub_cancel] using abs_sub a (a-b)
  exact hh.trans (add_le_add h (he.trans (mul_le_mul_of_nonneg_right hD ht)))

theorem system {q : ℕ} (hP : D.P (q-1) < ⊤) :
    System c.G (c.J D.k) q r (Real.sqrt 3 * Λ) (sourceBound q Λ (D.P (q-1)).toReal) := by
  intro n hn hnq t ht L C hc
  obtain ⟨v,hv,hv',hv₁,hv₂⟩ := intrinsic_bound D c hn hnq ht hP
  refine ⟨v,hv,hv',fun d hd => ⟨?_,?_⟩⟩
  · intro i j k I hi x hx
    have hu := c.mem_target.mpr (ht.trans hx)
    have he := hc _ (metric_mem i j k hi) (chart_data c (second_regular D c)) hu
      (inverse_box D c hu)
    have h₁ := hv₁ x hx
    rw [show n-1 = (i::I).length by simp; omega] at h₁
    simp only [metricError,Pi.sub_apply,covariant_ricci c _ _ _ hu] at he
    exact split_estimate (h₁ _) he hd (cost_nonneg _ _ _ _)
  · intro j k I hi x hx
    have hu := c.mem_target.mpr (ht.trans hx)
    have he := hc _ (second_mem j k hi) (chart_data c (second_regular D c)) hu
      (inverse_box D c hu)
    have h₂ := hv₂ x hx
    rw [← hi] at h₂
    simp only [secondError,Pi.sub_apply,covariant_second c (second_regular D c) _ _ hu] at he
    exact split_estimate (h₂ _) he hd (cost_nonneg _ _ _ _)

end Curvature.Harmonic.ExteriorChart.Orders
