import Curvature.Strategy.Selected.Phases

/-!
# Size of the signed cap

Lemma `st:fd152-4:cap-size`. The joined pair agrees with the cutoff input on the unit ball, so the
Cartesian size of the signed input is at most `2 d_CE`. The requirement `C_prep d_CE ≤ ε` with
`C_prep ≥ 2` gives the remaining inequalities. The preparation uses the signed physical pair and
its auxiliary pair.
-/

open Set
open scoped ENNReal Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Strategy.Selected

open Extension.Classical (matrixField project)
open Harmonic (X)
open Provisional (Choices)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
  {p : Initial.Annulus.Parameters A}

/-- The size of a signed input is at most `2 d_CE`. -/
theorem size_le (D : Initial.Annulus.CutoffInput p) (s : Sign) :
    (signed D s).d.η.toReal ≤ 2 * weight D := by
  have h : D.d.η ≤ 2 * NormalGraph.referenceSize (joined D) := by
    rw [NormalGraph.referenceSize_eq]
    exact D.d.eta_eq.le.trans (joined D).input_le
  rw [signed_size]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (weight_finite D).ne) h).trans ?_
  rw [ENNReal.toReal_mul]
  rfl

namespace Datum

variable {P : Choices p} {q : Numbers} (Y : Datum.{u} P q)

/-- **Lemma** `st:fd152-4:cap-size`: `ε_in ≤ 2 d_CE ≤ ε ≤ m ≤ η`. -/
theorem cap_size : Y.input.d.η.toReal ≤ 2 * weight Y.D ∧ 2 * weight Y.D ≤ q.ε ∧
    q.ε ≤ q.m ∧ q.m ≤ q.η :=
  ⟨size_le Y.D Y.s,(mul_le_mul_of_nonneg_right q.two_le_Cprep (weight_nonneg Y.D)).trans
    Y.weight_le,q.ε_le_m,q.m_le_η⟩

/-- The buffered size: `C_I ε_in ≤ ε` when `C_prep ≥ 2 C_I`. -/
theorem cap_buffer (h : 2 * q.CI ≤ q.Cprep) : q.CI * Y.input.d.η.toReal ≤ q.ε := by
  have h₁ := mul_le_mul_of_nonneg_left Y.cap_size.1 (zero_le_one.trans q.one_le_CI)
  have h₂ := mul_le_mul_of_nonneg_right h (weight_nonneg Y.D)
  linarith [Y.weight_le]

theorem size_le_η : Y.input.d.η.toReal ≤ q.η :=
  Y.cap_size.1.trans (Y.cap_size.2.1.trans (Y.cap_size.2.2.1.trans Y.cap_size.2.2.2))

/-- The preparation of a selected datum uses the normalized physical pair, which is the cap pair of
the slab, and the auxiliary pair formed with the cutoff at `4x`. -/
theorem cap_pairs (x : X) :
    (Y.framed.g (0,x) = RicciCoordinates.form (Y.input.h x) ∧
      ∀ v w, Y.framed.product.k (0,x) v w = RicciCoordinates.form (Y.input.l x) v w) ∧
    Y.input.h x = matrixField (joined Y.D).g ((4:ℝ) • x) ∧
    Y.input.l x = (4 * Y.s.val) • matrixField (joined Y.D).k ((4:ℝ) • x) ∧
    Y.input.g x = 1 + p.cut.χ ((4:ℝ) • x) • (matrixField (joined Y.D).g ((4:ℝ) • x) - 1) ∧
    Y.input.k x = project (Y.input.g x)
      (p.cut.χ ((4:ℝ) • x) • (4 * Y.s.val) • matrixField (joined Y.D).k ((4:ℝ) • x)) :=
  ⟨Y.cap_fields x,signed_entries Y.D Y.s x⟩

end Datum
end Curvature.Strategy.Selected
