import Curvature.Exterior.GraphJets.Coefficients.Smooth
import Curvature.Exterior.GraphJets.Equation.Regular

/-!
# Coefficient maps evaluated on the actual graph

Lemma 70.11 (`st:fd094-1:graph-jets`). The spacetime derivative in
the source is taken before restricting to the graph, so its time
column is retained. The same compact range works for every time,
chart and allowed amplitude.
-/

open Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphJets

open Einstein (X Mat SpatialVector metric)
open Interior (O)

variable {p : Parameters} {η τ M H : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} (d : Comparison p η f j c τ M C)

section Values

variable (Y : ℝ × SpatialVector → SpatialVector) (t : ℝ) (z : SpatialVector)

def state : Coefficients.State := ((d.G (d.graph Y t z)).val,slope d Y t z)

def Q₁ : Coefficients.Jet := fderiv ℝ (metric d.G) (d.graph Y t z)

theorem A_state : A d Y t z = Coefficients.A (state d Y t z) :=
  A_eq d Y t z

theorem forcing_state : forcing d Y t z = Coefficients.J (state d Y t z) (Q₁ d Y t z) := by
  rw [Coefficients.J_apply,forcing]
  simp only [A_state]
  rfl

end Values

variable {Y : ℝ × SpatialVector → SpatialVector} {t : ℝ} {z : SpatialVector}
    (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j))

include h ht

theorem state_mem (hz : z ∈ O (3/8)) : state d Y t z ∈ Coefficients.K := by
  refine ⟨Einstein.symm _,(d.metric_frobenius (d.graph_target h.inverse ht hz)).trans h.small,?_⟩
  change ‖slope d Y t z‖ ≤ 1/4
  rw [slope_eq]
  exact (h.slope t ht z hz).trans (min_le_left _ _)

theorem state_smooth : ContDiffOn ℝ ∞ (state d Y t) (O (3/8)) :=
  ((Einstein.raw_smooth d.smooth).comp (d.graph_smooth h.inverse ht)
    (fun _ hz => d.contains (d.graph_target h.inverse ht hz))).prodMk (slope_smooth h ht)

theorem Q₁_smooth : ContDiffOn ℝ ∞ (Q₁ d Y t) (O (3/8)) :=
  ((model_metric d).smooth.fderiv_of_isOpen (model_metric d).isOpen
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).comp (d.graph_smooth h.inverse ht) (graph_regular h ht)

end Curvature.Exterior.GraphJets
