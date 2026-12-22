import Curvature.Optical.ParallelFrame.Coordinate.Basic
import Curvature.Heat.Plane.Flux

/-!
# Comparing Cartesian metric and connection arrays

For `st:fd096-1:frame-coordinate` the initial estimate comes from
the Christoffel formula. At later times use metric compatibility
in reverse and take the connection trace for the area density.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical

open Sharp (X)
open Sharp.Frame (basis)
open Heat.Plane (Mat Comparable)
open Sobolev (axis)

namespace ParallelFrame

variable {Λ : ℝ} (P : Comparable Λ) {x v : X} {b : ℝ}

def gram : Curvature.Chart.Form X →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap {
    toFun := fun G => Matrix.of fun i j => G (axis i) (axis j)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem matrix_partial (x u : X) (i j : Fin 2) :
    fderiv ℝ P.matrix x u i j = fderiv ℝ P.g x u (axis i) (axis j) := by
  have he : P.matrix = gram ∘ P.g := rfl
  erw [he,(gram.hasFDerivAt.comp x
    (P.smooth.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

theorem matrix_regular : ContDiff ℝ ∞ P.matrix :=
  gram.contDiff.comp P.smooth

theorem norm_le_pair (hb : 0 ≤ b) (h : ∀ i, |P.g x v (axis i)| ≤ b) :
    ‖v‖ ≤ 2 * Λ * b := by
  have hp := P.pos
  rcases (norm_nonneg v).eq_or_lt with hv|hv
  · rw [← hv]
    positivity
  have he : P.g x v v ≤ ∑ _i : Fin 2, ‖v‖ * b := by
    calc
      _ = P.g x v (∑ i, v i • axis i) := by rw [Sobolev.sum_coord_axis]
      _ ≤ _ := by
        rw [map_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_smul,smul_eq_mul]
        exact (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul (PiLp.norm_apply_le v i) (h i) (abs_nonneg _) (norm_nonneg _)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at he
  apply le_of_mul_le_mul_left _ hv
  rw [← sq]
  exact ((inv_mul_le_iff₀ hp).mp ((P.bounds x v).1.trans he)).trans_eq (by ring)

theorem gamma_pair_bound (x : X) (i j k : Fin 2) {b : ℝ}
    (h : ∀ i j k, |fderiv ℝ P.matrix x (axis i) j k| ≤ b) :
    |P.g x (Curvature.Chart.christoffel P.g x (axis i) (axis j)) (axis k)| ≤ 3*b := by
  rw [P.chart.christoffel_lower (mem_univ x),
    ← matrix_partial P,← matrix_partial P,← matrix_partial P,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have he := (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (h i j k) (h j i k))) (h k i j))
  linarith only [he,(abs_nonneg _).trans (h i j k)]

end ParallelFrame

namespace BroadFace

open ParallelFrame (triple_entry_le norm_two_le triple_le matrix_partial norm_le_pair)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X}

local notation "D" => ClosedData.cylinder 0 s X

theorem gamma_initial (x : X) (i j : Fin 2) :
    ‖Curvature.Chart.christoffel (H.P 0).g x (axis i) (axis j)‖ ≤ 6*Λ * ‖H.initialGradient x‖ := by
  have hh (i j k : Fin 2) : |fderiv ℝ (H.P 0).matrix x (axis i) j k| ≤ ‖H.initialGradient x‖ :=
    triple_entry_le (H.initialGradient x) i j k
  exact (norm_le_pair (H.P 0) (by positivity : 0 ≤ 3 * ‖H.initialGradient x‖)
    (fun k => ParallelFrame.gamma_pair_bound (H.P 0) x i j k hh)).trans_eq (by ring)

theorem gamma_norm (z : ℝ × X) (i j : Fin 2) :
    ‖Curvature.Chart.christoffel (H.P z.1).g z.2 (axis i) (axis j)‖ ≤ 2 * ‖H.connectionArray z‖ :=
  norm_two_le (norm_nonneg _) fun k => triple_entry_le (H.connectionArray z) i k j

theorem metric_axis (hz : z ∈ D) (v : X) (i : Fin 2) :
    |(H.P z.1).g z.2 v (axis i)| ≤ Λ * ‖v‖ := by
  have hΛ := H.one_le
  have ho := H.evolution.orthogonal hz.1 z.2
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  exact (ho.cauchy v (axis i)).trans ((mul_le_mul ((H.P z.1).bounds z.2 v).2
    (ParallelFrame.axis_length ho i).2 (ParallelFrame.axis_length ho i).1
      (by positivity)).trans_eq (by ring))

theorem metricGradient_le (hz : z ∈ D) :
    ‖H.metricGradient z‖ ≤ 16*Λ * ‖H.connectionArray z‖ := by
  have hΛ := H.one_le
  have hh (i j k : Fin 2) :
      |(H.P z.1).g z.2 (Curvature.Chart.christoffel (H.P z.1).g z.2 (axis i) (axis j))
        (axis k)| ≤ Λ * (2 * ‖H.connectionArray z‖) :=
    (H.metric_axis hz _ _).trans (mul_le_mul_of_nonneg_left (H.gamma_norm _ i j)
      (zero_le_one.trans hΛ))
  refine (triple_le (by positivity : 0 ≤ 4*Λ * ‖H.connectionArray z‖)
    (F := H.metricGradient z) ?_).trans_eq (by ring)
  intro i j k
  change |fderiv ℝ (H.P z.1).matrix z.2 (axis i) j k| ≤ _
  rw [matrix_partial,(H.P z.1).chart.compatible (mem_univ _),
    (H.P z.1).symm z.2 (axis j)]
  exact (abs_add_le _ _).trans ((add_le_add (hh i j k) (hh i k j)).trans_eq (by ring))

theorem densityGradient_le (z : ℝ × X) :
    ‖H.densityGradient z‖ ≤ 4*Λ * ‖H.connectionArray z‖ := by
  have hΛ := H.one_le
  refine (norm_two_le (by positivity : 0 ≤ 2 * ‖H.connectionArray z‖ * Λ)
    (F := H.densityGradient z) ?_).trans_eq (by ring)
  intro i
  change ‖fderiv ℝ (H.P z.1).ρ z.2 (axis i)‖ ≤ _
  rw [Real.norm_eq_abs,(H.P z.1).density_partial,Fin.sum_univ_two,abs_mul,
    abs_of_pos ((H.P z.1).density_pos _)]
  exact mul_le_mul ((abs_add_le _ _).trans ((add_le_add
    (triple_entry_le (H.connectionArray z) i 0 0)
    (triple_entry_le (H.connectionArray z) i 1 1)).trans_eq (two_mul _).symm))
    ((H.P z.1).density _).2 ((H.P z.1).density_pos _).le (by positivity)

end BroadFace
end Curvature.Optical
