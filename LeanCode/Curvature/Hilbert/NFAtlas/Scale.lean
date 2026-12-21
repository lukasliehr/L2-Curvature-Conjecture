import Curvature.Hilbert.NFAtlas.Basic
import Curvature.Hilbert.NFAtlas.Matrix
import Curvature.ClassicalLapse.MetricComparison
import Curvature.Calculus.MatrixBounds

/-!
# Uniform ellipticity and the scale of the top order

Each chart uses the full metric comparison up to the edge of its
target. The growth estimate at order m+1 uses the positive root
of one plus the size of the top order. All lower powers are bounded
by the same quantity.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

namespace NFAtlas
open Mixed (derivs unitIndex subindices binomial)
open Weighted (degree)
open Sobolev (axis)

open RicciCoordinates (Mat)
open Matrix

def root (m : ℕ) (u : ℝ) := (1+u) ^ (((m+1 : ℕ) : ℝ)⁻¹)

theorem root_one (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : 1 ≤ root m u :=
  Real.one_le_rpow (le_add_of_nonneg_right hu) (by positivity)

theorem root_power (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : root m u ^ (m+1) = 1+u := by
  rw [root,← Real.rpow_mul_natCast (by positivity),inv_mul_cancel₀ (by positivity),Real.rpow_one]

theorem root_le {m j : ℕ} (hj : j ≤ m+1) {u : ℝ} (hu : 0 ≤ u) :
    root m u ^ j ≤ 1+u :=
  (pow_le_pow_right₀ (root_one m hu) hj).trans_eq (root_power m hu)

private theorem abs_entry (P : Mat 3) (a b : Fin 3) : |P a b| ≤ ‖P‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,frobenius_norm_sq]
  exact (Finset.single_le_sum (f := fun j => P a j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, P i j ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))

def baseCost (W : ℝ) := max 1 (√3 * (W * Real.exp (2*W*W)))

theorem base_one (W : ℝ) : 1 ≤ baseCost W := le_max_left _ _

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {d : ℝ} (F : Family A 0 d 0)
    (t : ℝ) (ht : t ∈ Icc 0 d) (i : Fin (N+1))
    {m q : ℕ} {B W : ℝ} {x : X}

include ht in
theorem matrix_bounds (h : F.Limited q W) (hx : x ∈ (A.chart i).target) (a b : Fin 3) :
    let G := metricMatrix (A.chart i) (F.g t) x
    |G a b| ≤ baseCost W ∧ |G⁻¹ a b| ≤ baseCost W := by
  intro G
  let L := F.c*F.C
  have hl : 1 ≤ L := one_le_mul_of_one_le_of_one_le F.one F.one_le_C
  have hp := zero_lt_one.trans_le hl
  have hs : G.IsSymm := (Harmonic.metricMatrix_two (F.metric t ht) (A.atlas i)).symm x hx
  have hc : F.C ≤ Real.exp (2*W*W) := by
    rw [Family.C,sub_zero,Real.exp_le_exp]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h.time (by norm_num)) h.kinetic F.K_nonneg
      (mul_nonneg (by norm_num) (zero_le_one.trans h.one))
  have hb : √3 * L ≤ baseCost W := by
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h.constant hc (zero_le_one.trans F.one_le_C) (zero_le_one.trans h.one))
        (Real.sqrt_nonneg _)
  have he := F.matrices t ht i x hx
  have hP (P : Mat 3) (hs : P.IsSymm)
      (hc : ∀ v : X, L⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ P *ᵥ v.ofLp ∧
        v.ofLp ⬝ᵥ P *ᵥ v.ofLp ≤ L * ‖v‖^2) : |P a b| ≤ baseCost W := by
    have hu := (MatrixBounds.elliptic hs (inv_pos.mpr hp)
      ((inv_le_one_of_one_le₀ hl).trans hl) hc).1
    push_cast at hu
    exact (abs_entry P a b).trans (hu.trans hb)
  exact ⟨hP G hs (fun v => (he v).1),hP G⁻¹ hs.inv (fun v => (he v).2)⟩

end NFAtlas
end Curvature.ClassicalLapse
