import Curvature.Exterior.GraphJets.Differentiated.Hessian

/-!
# Cartesian words and operator norms

For `st:fd094-1:graph-jets`, changing the enumeration of a subset
does not affect its value. This lets the estimate on a single
ordered word use the operator norm of each subword.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphJets

open Einstein (SpatialVector Mat)
open Extension.Ball.Density (D₂)
open Optical.Partition (D D_enum D_smooth label injective_label mem_label)
open Sobolev (axis directional)
open Graph.JetBound (finite)

set_option synthInstance.maxSize 3072

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set SpatialVector} {a : SpatialVector → E} {g : SpatialVector → ℝ}
    {q : ℕ} {z : SpatialVector}

def word (σ : Fin q → Fin 3) (a : SpatialVector → E) : SpatialVector → E :=
  directional (List.ofFn (axis ∘ σ)) a

theorem word_eval (ho : IsOpen Ω) (ha : ContDiffOn ℝ ∞ a Ω) (hz : z ∈ Ω)
    (σ : Fin q → Fin 3) :
    word σ a z = iteratedFDeriv ℝ q a z (axis ∘ σ) :=
  Sobolev.directional_eq_iteratedFDeriv ho (ha.of_le (finite q)) le_rfl _ hz

theorem word_labels (ho : IsOpen Ω) (ha : ContDiffOn ℝ ∞ a Ω) (σ : Fin q → Fin 3) :
    EqOn (word σ a) (D Finset.univ (axis ∘ σ) a) Ω := by
  intro z hz
  rw [word_eval ho ha hz,D_enum ho ha hz _ _ id Function.injective_id (by simp)]
  rfl

theorem word_smooth (ho : IsOpen Ω) (ha : ContDiffOn ℝ ∞ a Ω) (σ : Fin q → Fin 3) :
    ContDiffOn ℝ ∞ (word σ a) Ω :=
  (D_smooth ho ha Finset.univ (axis ∘ σ)).congr (word_labels ho ha σ)

theorem word_bound (ho : IsOpen Ω) (ha : ContDiffOn ℝ ∞ a Ω) (hz : z ∈ Ω)
    (σ : Fin q → Fin 3) : ‖word σ a z‖ ≤ ‖iteratedFDeriv ℝ q a z‖ := by
  rw [word_eval ho ha hz]
  exact (iteratedFDeriv ℝ q a z).unit_le_opNorm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => (Sobolev.norm_axis _).le)

theorem subset_bound (ho : IsOpen Ω) (ha : ContDiffOn ℝ ∞ a Ω) (hz : z ∈ Ω)
    (σ : Fin q → Fin 3) (S : Finset (Fin q)) :
    ‖D S (axis ∘ σ) a z‖ ≤ ‖iteratedFDeriv ℝ S.card a z‖ := by
  rw [D_enum ho ha hz S _ (label S) (injective_label S) (mem_label S)]
  exact (iteratedFDeriv ℝ S.card a z).unit_le_opNorm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => (Sobolev.norm_axis _).le)

theorem subset_hessian (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω) (hz : z ∈ Ω)
    (σ : Fin q → Fin 3) (S : Finset (Fin q)) :
    ‖D₂ (D S (axis ∘ σ) g) z‖ ≤ 3 * ‖iteratedFDeriv ℝ (S.card+2) g z‖ := by
  rw [← commute_hessian ho hg hz]
  exact (subset_bound ho (hessian_smooth ho hg) hz σ S).trans (hessian_operator ho hg hz S.card)

end Curvature.Exterior.GraphJets
