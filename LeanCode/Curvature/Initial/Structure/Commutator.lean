import Curvature.Initial.Structure.Commutator.Gradient
import Curvature.Initial.Structure.Commutator.Coordinate

/-!
# Transport of divergence

For `st:x3-067:leaf-commutators`, pass the coordinate bracket
identity to the regular level datum. We first use the ambient
divergence on the open domain of the data. Its trace formula
works for every finite-dimensional normed model.
-/

open Filter Module Set IsManifold Manifold VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Data
open Atlas

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {X Y : TangentField V M} {χ : OpenPartialHomeomorph M V}

local notation "I" => 𝓘(ℝ,V)

def ambientDiv (X : TangentField V M) (p : M) :=
  LinearMap.trace ℝ _ (D.metric.vectorDerivative X p).toLinearMap

theorem ambientDiv_coords (hχ : χ ∈ maximalAtlas I ∞ M) (hc : p ∈ χ.source)
    (hp : p ∈ U) (hX : SmoothOn X U) :
    D.ambientDiv X p = Coordinate.div (coefficients χ g) (vectorCoords χ X) (χ p) := by
  let e := Atlas.differential hχ hc
  let A := fderiv ℝ (vectorCoords χ X) (χ p) +
    Chart.christoffel (coefficients χ g) (χ p) (vectorCoords χ X (χ p))
  have he : e.toLinearEquiv.conj (D.metric.vectorDerivative X p).toLinearMap = A.toLinearMap := by
    apply LinearMap.ext
    intro w
    change e (D.metric.vectorDerivative X p (e.symm w)) = A w
    have H := D.metric.toSmoothMetric.vectorDerivative_inChart hχ hc
      ((hX.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)) (e.symm w)
    rw [← vectorCoords_apply hχ hc X,
      show Atlas.differential hχ hc (e.symm w) = w from e.apply_symm_apply w,
      (D.metric.toSmoothMetric.chart_metric hχ).christoffel_symm (χ.map_source hc)] at H
    exact H
  exact (LinearMap.trace_conj' (D.metric.vectorDerivative X p).toLinearMap e.toLinearEquiv).symm.trans
    (congrArg (LinearMap.trace ℝ V) he)

theorem ambientDiv_action (hχ : χ ∈ maximalAtlas I ∞ M) (hc : p ∈ χ.source)
    (hp : p ∈ U) (hX : SmoothOn X U) (Y : TangentField V M) :
    act Y (D.ambientDiv X) p =
      fderiv ℝ (Coordinate.div (coefficients χ g) (vectorCoords χ X)) (χ p)
        (vectorCoords χ Y (χ p)) := by
  letI := FiniteDimensional.complete ℝ V
  have he : D.ambientDiv X =ᶠ[𝓝 p] Coordinate.div (coefficients χ g) (vectorCoords χ X) ∘ χ := by
    filter_upwards [D.open_set.eventually_mem hp,χ.open_source.eventually_mem hc] with q hq hq'
    exact D.ambientDiv_coords hχ hq' hq hX
  have hv := (vectorCoords_regularAt_iff hχ hc (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).mpr
    (hX.contMDiffAt (D.open_set.mem_nhds hp))
  have hg := ((D.metric.toSmoothMetric.chart_metric hχ).smooth_christoffel.contDiffAt
    (χ.open_target.mem_nhds (χ.map_source hc))).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (Coordinate.div (coefficients χ g) (vectorCoords χ X)) (χ p) :=
    Chart.traceL.differentiableAt.comp _
      (((hv.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).add
        (hg.clm_apply (hv.differentiableAt (by simp))))
  rw [act_coord hχ hc he hd,vectorCoords_apply hχ hc]

theorem ambientDiv_bracket (hp : p ∈ U) (hX : SmoothOn X U) (hY : SmoothOn Y U) :
    D.ambientDiv (mlieBracket I X Y) p =
      act X (D.ambientDiv Y) p - act Y (D.ambientDiv X) p := by
  let χ := chartAt V p
  have hχ : χ ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hc : p ∈ χ.source := mem_chart_source V p
  have hv := (vectorCoords_regularAt_iff hχ hc (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).mpr
    (hX.contMDiffAt (D.open_set.mem_nhds hp))
  have hw := (vectorCoords_regularAt_iff hχ hc (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).mpr
    (hY.contMDiffAt (D.open_set.mem_nhds hp))
  have he : vectorCoords χ (mlieBracket I X Y) =ᶠ[𝓝 (χ p)]
      lieBracket ℝ (vectorCoords χ X) (vectorCoords χ Y) := by
    have hm : χ p ∈ χ.target ∩ χ.symm ⁻¹' U :=
      ⟨χ.map_source hc, show χ.symm (χ p) ∈ U by rwa [χ.left_inv hc]⟩
    filter_upwards [(χ.isOpen_inter_preimage_symm D.open_set).eventually_mem hm] with y hy
    obtain ⟨q,hq,rfl⟩ := χ.surjOn hy.1
    have hu : q ∈ U := by
      have hh : χ.symm (χ q) ∈ U := hy.2
      rwa [χ.left_inv hq] at hh
    rw [vectorCoords_apply hχ hq]
    exact chart_bracket hχ hq
      ((hX.contMDiffAt (D.open_set.mem_nhds hu)).mdifferentiableAt (by simp))
      ((hY.contMDiffAt (D.open_set.mem_nhds hu)).mdifferentiableAt (by simp))
  rw [D.ambientDiv_coords hχ hc hp (bracket_smooth D.open_set hX hY),
    D.ambientDiv_action hχ hc hp hY,D.ambientDiv_action hχ hc hp hX,
    ← Coordinate.bracket (D.metric.toSmoothMetric.chart_metric hχ) (χ.map_source hc) hv hw]
  unfold Coordinate.div
  rw [he.fderiv_eq,he.eq_of_nhds]

/-- The extra contribution to the ambient trace is the normal
derivative of the lapse. -/
theorem ambientDiv_transport (hp : p ∈ U) :
    D.ambientDiv (transport g u) p = D.c p + q g u p := by
  letI := tangent_finite I p
  let n := normal g u p
  have he : (D.metric.vectorDerivative (transport g u) p).toLinearMap =
      (mvfderiv I (lapse g u) p).toLinearMap.smulRight n +
        lapse g u p • (D.shape p + (g p n).toLinearMap.smulRight (D.alpha p)) := by
    apply LinearMap.ext
    intro v
    obtain ⟨X,_,rfl⟩ := prescribed p v
    change D.metric.toSmoothMetric.cov X (lapse g u • normal g u) p =
      act X (lapse g u) p • n + lapse g u p • (D.shape p (X p) + g p n (X p) • D.alpha p)
    rw [D.metric.toSmoothMetric.cov_leibniz X
      ((D.smooth_normal.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp))
      ((D.smooth_lapse.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)),
      D.metric.symm p n (X p),← D.derivative_normal hp]
    rfl
  rw [ambientDiv,he,map_add,map_smul,map_add,LinearMap.trace_smulRight,LinearMap.trace_smulRight]
  change q g u p + lapse g u p * (D.mean p + g p n (D.alpha p)) = _
  rw [D.metric.symm p n (D.alpha p),D.alpha_orthogonal hp,add_zero,add_comm]
  rfl

end Curvature.Initial.LocalLevels.Data
