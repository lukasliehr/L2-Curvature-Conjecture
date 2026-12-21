import Curvature.Parabolic.Composition.Array.Projection

/-!
# Graph coefficient hypotheses and the six-coordinate seminorm

Definition `st:parabolic:coefficients` (i). The matrix lives in the
Euclidean space of its four ordered entries, with symmetry imposed
separately. The time coordinate occurs first, followed by two base
coordinates, height and two slopes. The two norms are added before
taking the supremum for a given multi-index.
-/

open Filter Set Metric
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Coefficients
open Composition (X Z)
open Sobolev (directional indices MultiIndex)

abbrev Domain := ℝ × X × Z

def slope (z : Z) : X := WithLp.toLp 2 fun i : Fin 2 => z i.succ

structure Data (a : Domain → Mat) (b : Domain → ℝ) (y₀ : X) (r : ℝ) : Prop where
  pos : 0 < r
  smooth_a : ContDiff ℝ ∞ a
  smooth_b : ContDiff ℝ ∞ b
  symm : ∀ x i j, a x (i,j) = a x (j,i)
  exterior : ∀ t y z t' y' z', r < ‖y-y₀‖ → r < ‖y'-y₀‖ → slope z = slope z' →
    a (t,y,z) = a (t',y',z') ∧ b (t,y,z) = b (t',y',z')
  zero : ∀ t y z, r < ‖y-y₀‖ → slope z = 0 → a (t,y,z) = 0 ∧ b (t,y,z) = 0

def axes (k : ℕ) (u : MultiIndex 2) (v : MultiIndex 3) : List Domain :=
  List.replicate k (1,0) ++ (Composition.axes u v).map fun w => (0,w)

def Γ (a : Domain → Mat) (b : Domain → ℝ) (ρ : ℝ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range 6, ∑ u ∈ indices 2 (5-k), ∑ v ∈ indices 3 (5-k-∑ i, u i),
    ⨆ t : ℝ, ⨆ _ : t ∈ Icc (0:ℝ) 1, ⨆ y : X, ⨆ z : Z, ⨆ _ : ‖z‖ ≤ ρ,
      ‖directional (axes k u v) a (t,y,z)‖ₑ + ‖directional (axes k u v) b (t,y,z)‖ₑ

variable {a : Domain → Mat} {b : Domain → ℝ} {y₀ : X} {r : ℝ}

theorem Data.exterior_point (h : Data a b y₀ r) : ∃ y₁ : X, r < ‖y₁-y₀‖ := by
  refine ⟨(r+1) • Sobolev.axis (0 : Fin 2) + y₀,?_⟩
  rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (by linarith [h.pos] : 0 ≤ r+1)]
  simp [Sobolev.axis]

theorem Data.spatial (h : Data a b y₀ r) {y₁ : X} (he : r < ‖y₁-y₀‖) (t : ℝ) :
    Composition.Exterior (fun w => a (t,w)) y₀ y₁ r ∧
    Composition.Exterior (fun w => b (t,w)) y₀ y₁ r :=
  ⟨fun y hy z => (h.exterior t y z t y₁ z hy he rfl).1,
   fun y hy z => (h.exterior t y z t y₁ z hy he rfl).2⟩

end Curvature.Parabolic.Coefficients
