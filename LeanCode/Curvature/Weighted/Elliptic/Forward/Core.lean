import Curvature.Weighted.Elliptic.Forward.End
import Curvature.Weighted.Elliptic.CentralEmbedding
import Curvature.Weighted.Elliptic.Source.Uniform

/-!
# Forward Laplace estimate on each partition support

Theorem 16.25(1). Restrict the comparison to the closed support in
the chart. On a core, the same weighted estimate as on the ends
applies because the coordinate weight dominates one and the symbols
are uniformly bounded on the ball of radius two.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix volumeMeasure)
open Harmonic.Buffered (symbols)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

def twoBall : Region := ⟨Metric.ball (0:X) 2,Metric.isOpen_ball⟩

def symbolCost (Λ : ℝ) (G : ℝ≥0∞) := ENNReal.ofReal ((3/2)*Λ) * G *
  volume (Metric.ball (0:X) 2) ^ (3:ℝ)⁻¹

def coreLaplaceCost (Λ : ℝ) (G : ℝ≥0∞) :=
  ENNReal.ofReal (√3 * Λ) * (ENNReal.ofReal (√2) + symbolCost Λ G * Ordered.sixCost)

theorem coreLaplaceCost_finite (Λ : ℝ) {G : ℝ≥0∞} (hG : G < ⊤) :
    coreLaplaceCost Λ G < ⊤ := by
  have hh : volume (Metric.ball (0:X) 2) < ⊤ := measure_ball_lt_top
  have hs := Ordered.sixCost_finite
  unfold coreLaplaceCost symbolCost
  finiteness

namespace CoreAtlas
variable (A : CoreAtlas M)

def laplaceCost (Λ : ℝ) (Q G : ℝ≥0∞) (q : A.Index) :=
  Sum.elim (A.endLaplaceCost Λ Q) (fun _ => coreLaplaceCost Λ G) q

theorem laplaceCost_finite (Λ : ℝ) {Q G : ℝ≥0∞} (hQ : Q < ⊤) (hG : G < ⊤)
    (q : A.Index) : A.laplaceCost Λ Q G q < ⊤ := by
  cases q with
  | inl i => exact A.endLaplaceCost_finite Λ hQ i
  | inr _ => exact coreLaplaceCost_finite Λ hG

end CoreAtlas

namespace AtlasData
variable (A : AtlasData hg) {u : M → ℝ}

theorem core_three (j : Fin A.nc) :
    eLpNorm (symbols (metricMatrix (A.cores j) g)) 3 (vol twoBall) ≤ symbolCost A.Λ A.Gc := by
  rw [← eLpNorm_enorm]
  have hh := eLpNorm_le_of_ae_enorm_bound (p := 3)
    (f := fun x => ‖symbols (metricMatrix (A.cores j) g) x‖ₑ)
    (μ := vol twoBall) ((ae_restrict_mem twoBall.isOpen.measurableSet).mono
      fun _ hx => (enorm_eq_self _).le.trans (A.core_symbols j hx))
  rw [vol,Measure.restrict_apply_univ,ENNReal.toReal_ofNat,smul_eq_mul] at hh
  exact hh

theorem laplace_core (j : Fin A.nc) {z : X → ℝ} (hz : MemWeighted ⊤ 2 (-1/2) z) :
    eLpNorm (Geometric.laplace ⊤ (metricMatrix (A.cores j) g) z) 2 (vol twoBall) ≤
      coreLaplaceCost A.Λ A.Gc * weightedNorm ⊤ 2 (-1/2) z := by
  have ht : (twoBall : Set X) ⊆ (A.chart (.inr j)).target :=
    (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 3)).trans (A.core_target j).symm.subset
  refine le_trans ?_ ((A.laplace_chart (.inr j) ht hz).trans ?_)
  · refine eLpNorm_mono fun x => ?_
    rw [norm_mul,Real.norm_of_nonneg (weight_pos x).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (weight_ge_one _)
  · unfold coreLaplaceCost
    rw [mul_assoc (ENNReal.ofReal (√3*A.Λ)),add_mul,mul_assoc _ Ordered.sixCost]
    exact mul_le_mul_right (add_le_add le_rfl (mul_le_mul_left (A.core_three j) _)) _

theorem laplace_piece (hu : A.MemScalar 2 (-1/2) u) (q : A.Index) :
    let S := A.chart q '' tsupport (A.ζ q)
    let z := A.scalarPiece u q
    let G := metricMatrix (A.chart q) g
    eLpNorm (fun x => A.coordinateWeight q x * Geometric.laplace ⊤ G z x) 2
      (volume.restrict S) ≤
      A.laplaceCost A.Λ A.Qg A.Gc q * (pieceCost * A.scalarNorm 2 (-1/2) u) := by
  intro S z G
  refine le_trans ?_ (mul_le_mul_right (A.piece_bound le_rfl hu.1 q) _)
  cases q with
  | inl i =>
    have hh := A.laplace_end i (A.piece_weighted le_rfl hu (.inl i))
      (fun _ hx => A.piece_off (.inl i) _ hx)
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ ((A.image_target (.inl i)).trans
      (A.end_target i).subset))).trans hh
  | inr j =>
    have he : A.chart (.inr j) '' tsupport (A.ζ (.inr j)) ⊆ (twoBall : Set X) :=
      image_subset_iff.mpr fun _ hp => (A.core_support j hp).2
    dsimp only [CoreAtlas.coordinateWeight,Sum.elim]
    simp only [one_mul]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ he)).trans
      (A.laplace_core j (A.piece_weighted le_rfl hu (.inr j)))

end AtlasData
end Curvature.Weighted.Elliptic
