import Curvature.Geometry.RiemannianGauss

/-!
# The Ricci tensor of a Riemannian surface

For Lemma 49.9(c), `st:initial-angular:structure`, contract the
curvature in an orthonormal pair. Alternation kills both off-diagonal
entries and identifies the two diagonal entries. The extension from
these entries uses bilinearity in the actual tangent space.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.IsRiemannian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M} (h : IsRiemannian 𝓘(ℝ,E) g) {x : M}

local notation "I" => 𝓘(ℝ,E)

theorem ricci_two_entries (e : Basis (Fin 2) ℝ (TangentSpace I x))
    (he : Observer.OrthoFrame (g x).toBilinForm e) (i j : Fin 2) :
    h.toSmoothMetric.ricciValue x (e i) (e j) =
      h.toSmoothMetric.scalar x / 2 * g x (e i) (e j) := by
  let H := h.toSmoothMetric
  obtain ⟨hr,_⟩ := H.signed_traces (ε := fun _ : Fin 2 => 1) (b := e)
    (fun _ => one_mul 1) he
  have ha (a b c : Fin 2) : H.four x (e a) (e a) (e b) (e c) = 0 := by
    linarith only [H.four_swap_first (e a) (e a) (e b) (e c)]
  have hb (a b c : Fin 2) : H.four x (e a) (e b) (e c) (e c) = 0 := by
    linarith only [H.four_swap_last (e a) (e b) (e c) (e c)]
  have hc : H.four x (e 1) (e 0) (e 1) (e 0) = H.four x (e 0) (e 1) (e 0) (e 1) := by
    rw [H.four_swap_first (e 1),H.four_swap_last (e 0) (e 1),neg_neg]
  have hg (a b : Fin 2) : g x (e a) (e b) = if a = b then 1 else 0 := he a b
  rw [h.scalar_two e he,hg]
  change H.ricciValue x _ _ = 2 * H.four x _ _ _ _ / 2 * _
  rw [hr,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [ha,hb,hc]

theorem ricci_two (e : Basis (Fin 2) ℝ (TangentSpace I x))
    (he : Observer.OrthoFrame (g x).toBilinForm e) (v w : TangentSpace I x) :
    h.toSmoothMetric.ricciValue x v w = h.toSmoothMetric.scalar x / 2 * g x v w := by
  let H := h.toSmoothMetric
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    (Chart.ricci (H.representative x) (extChartAt I x x)).toBilinForm.comp
      (chartD I x x).toLinearMap (chartD I x x).toLinearMap
  have hh : B = (H.scalar x / 2) • (g x).toBilinForm := by
    apply e.ext
    intro i
    apply e.ext
    intro j
    exact h.ricci_two_entries e he i j
  exact congrArg (fun T : LinearMap.BilinForm ℝ (TangentSpace I x) => T v w) hh

end Curvature.IsRiemannian
