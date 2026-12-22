import Curvature.Initial.ShellCutoff
import Curvature.Initial.SelectedAngular

/-!
# The common constant for the first three Cartesian rows
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CartesianBuffer
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open StripSelection (Frame phase)
open CutoffData (U R)
open SelectedAngular (Seed globalSize mixedSize mixed)
open ShellRound (entry component length)
open Sobolev (axis directional)
open CapArea (frame)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

variable {M ε : ℝ} {V : Seed} {w : Sphere} {x : Ambient}

def after (φ : CutoffData.Spatial) (C : ℕ → ℝ) (M : ℝ) (j : ℕ) :=
  max (ShellCutoff.cost φ C j) (if j = 1 then 3 * SelectedAngular.constant M φ else 0)

def term (C H : ℕ → ℝ) (j : ℕ) := (3:ℝ)^((j:ℝ)/2) * max (C j) (H j)

def K (G : ℝ) (C H : ℕ → ℝ) :=
  1 + (8/7)*G + 2 * ∑ j ∈ Finset.Icc 1 3, term C H j

variable {G : ℝ} {C H : ℕ → ℝ}

theorem after_nonneg (φ : CutoffData.Spatial) (C : ℕ → ℝ) (M : ℝ) (j : ℕ) :
    0 ≤ after φ C M j :=
  (ShellCutoff.cost_nonneg φ C j).trans (le_max_left ..)

theorem after_one (φ : CutoffData.Spatial) (C : ℕ → ℝ) (M : ℝ) :
    3 * SelectedAngular.constant M φ ≤ after φ C M 1 := by
  rw [after,if_pos rfl]
  exact le_max_right ..

theorem above (h : ∀ j, 0 ≤ H j) (C : ℕ → ℝ) (j : ℕ) :
    H j ≤ term C H j :=
  (le_max_right ..).trans (le_mul_of_one_le_left ((h _).trans (le_max_right ..))
    (Real.one_le_rpow (by norm_num) (by positivity)))

theorem K_bound (_hG : 1 ≤ G) (h : ∀ j, 0 ≤ H j) (C : ℕ → ℝ) :
    1 + 8/7*G + 2*(H 1 + H 2 + H 3) ≤ K G C H := by
  have he : Finset.Icc 1 3 = ({1,2,3} : Finset ℕ) := by decide
  rw [K,he]
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3} : Finset ℕ)),Finset.sum_singleton]
  linarith only [above h C 1,above h C 2,above h C 3]

theorem K_one (hG : 1 ≤ G) (h : ∀ j, 0 ≤ H j) (C : ℕ → ℝ) : 1 ≤ K G C H := by
  linarith only [K_bound hG h C,hG,h 1,h 2,h 3]

theorem K_single (hG : 1 ≤ G) (h : ∀ j, 0 ≤ H j) (C : ℕ → ℝ) : H 1 ≤ K G C H := by
  linarith only [K_bound hG h C,hG,h 1,h 2,h 3]

theorem K_joint (hG : 1 ≤ G) (h : ∀ j, 0 ≤ H j) (C : ℕ → ℝ)
    {a b d : ℝ} (he : 0 ≤ ε) (ha : a ≤ H 1 * ε) (hb : b ≤ H 2 * ε)
    (hd : d ≤ H 3 * ε) : b + d + a ≤ K G C H * ε := by
  have hl : H 2 + H 3 + H 1 ≤ K G C H := by
    linarith only [K_bound hG h C,hG,h 1,h 2,h 3]
  exact (add_le_add (add_le_add hb hd) ha).trans
    (by simpa only [add_mul] using mul_le_mul_of_nonneg_right hl he)

end Curvature.Initial.CartesianBuffer
