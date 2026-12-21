import Curvature.Initial.Structure
import Curvature.Initial.Structure.Reduction
import Curvature.Initial.Structure.Commutator.Lapse

/-!
# Expanding the lapse equation

Lemma 53.7 (`st:PI-regx:Na-equation`).
The normal slots of k contribute two copies of the\nacceleration by symmetry.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    (k : BilinearField 𝓘(ℝ,V) M) {p : M}

local notation "I" => 𝓘(ℝ,V)
local notation "N" => normal g u

theorem smooth_combined_NN (hk : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField k) U) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun r => D.combined k r (N r) (N r)) U :=
  smooth_test_pair D.open_set (D.sourceTensor_smooth k hk) D.smooth_normal D.smooth_normal

theorem smooth_k_alpha_N (hk : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField k) U) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun r => k r (D.alpha r) (N r)) U := by
  refine (smooth_test_pair D.open_set hk D.smooth_alpha D.smooth_normal).congr ?_
  intro r _
  letI := tangent_finite I r
  exact (Optical.bilinear_ofBilinear (k r).toBilinForm _ _).symm

theorem source_lapse (hk : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField k) U)
    (hsym : ∀ r ∈ U, ∀ v w, k r v w = k r w v)
    (hphase : ∀ r ∈ U, D.mean r - normalPart g k u r = 1 - lapse g u r)
    (hp : p ∈ U) :
    q g u p - (lapse g u p)⁻¹ * D.levelLaplace (lapse g u) p =
      D.normSq p + D.combined k p (N p) (N p) + 2 * k p (D.alpha p) (N p) := by
  let x : level U u (u p) := ⟨p,hp,rfl⟩
  have he : D.levelLaplace (lapse g u) p = D.leafLaplace (u p) (lapse g u) x :=
    D.levelLaplace_eq (u p) (lapse g u) x
  rw [he]
  refine (D.lapse_equation (u p) x k hphase).2.trans ?_
  change D.phaseSource k p = _
  rw [phaseSource,D.combined_apply,D.normalK_action k hk D.open_set Subset.rfl hp
    D.smooth_normal D.smooth_normal,hsym p hp (N p) (D.metric.toSmoothMetric.cov N N p)]
  unfold alpha normalPart
  ring

end Curvature.Initial.LocalLevels.Data
