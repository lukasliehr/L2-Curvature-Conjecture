import Curvature.Restart.WeightedExterior.Basic

/-!
# Evolution in the fixed normal coordinates

For Lemmas 133.14 and 133.15 local extensions are allowed at zero.
Time derivatives of the original representatives are right
derivatives. The terminal extension, when used, is needed only
for the metric and the second fundamental form.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


def Joint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : Set ℝ) (R : ℝ) (f : ℝ → X → V) : Prop :=
  ∀ t ∈ J, ∀ x ∈ exterior R,
    ∃ F : ℝ × X → V, ∃ U : Set (ℝ × X), IsOpen U ∧ (t,x) ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      EqOn F (Function.uncurry f) (U ∩ (J ×ˢ (exterior R : Set X)))

structure Evolution (R Λ M b : ℝ) (g k : ℝ → X → Mat) (n : ℝ → X → ℝ) : Prop where
  end_pos : 0 < b
  slice : ∀ t ∈ Ico 0 b, Slice R Λ M (g t) (k t) (n t)
  g_smooth : Joint (Ico 0 b) R g
  k_smooth : Joint (Ico 0 b) R k
  n_smooth : Joint (Ico 0 b) R n
  dtg : ∀ t ∈ Ico 0 b, ∀ x ∈ exterior R, ∀ i j,
    derivWithin (fun s => g s x i j) (Ici 0) t = -2 * n t x * k t x i j
  dtk : ∀ t ∈ Ico 0 b, ∀ x ∈ exterior R, ∀ i j,
    derivWithin (fun s => k s x i j) (Ici 0) t =
      -nHess (g t) (n t) i j x + n t x * (ricci (g t) x i j - 2 * kSquare (g t) (k t) i j x)
  momentum : ∀ t ∈ Ico 0 b, ∀ x ∈ exterior R, ∀ j,
    (∑ i, ∑ a, (g t x)⁻¹ i a * (part i (fun y => k t y a j) x -
      ∑ l, (Γ (g t) l i a x * k t x l j + Γ (g t) l i j x * k t x a l))) = 0

structure Terminal (R b : ℝ) (g k : ℝ → X → Mat) : Prop where
  g_smooth : Joint (Icc 0 b) R g
  k_smooth : Joint (Icc 0 b) R k
  positive : ∀ x ∈ exterior R, (g b x).PosDef

end Curvature.Restart.Exterior
