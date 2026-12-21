import Curvature.Harmonic.CompactBalls
import Curvature.Geometry.AtlasConnection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Small charts with two-sided length control

Use an isometry at a single tangent space to normalize each chart.
Continuity in the operator norm gives quadratic bounds on a ball.
The upper bound controls straight segments, while the lower bound
controls the derivative of the chart on each tangent vector.

See `st:sequence:distance-cutoffs`.
-/

open Filter Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.DistanceCutoffs

open Atlas Bundle

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {g : BilinearField 𝓘(ℝ,E) M}

local notation "I₀" => 𝓘(ℝ,E)

variable (hg : IsRiemannian 𝓘(ℝ,E) g)

include hg

theorem normalized (p : M) :
    ∃ χ ∈ maximalAtlas I₀ ∞ M, p ∈ χ.source ∧ ∀ v, coefficients χ g (χ p) v v = ‖v‖^2 := by
  let ξ := chartAt E p
  have hξ : ξ ∈ maximalAtlas I₀ ∞ M := chart_mem_maximalAtlas p
  have hp : p ∈ ξ.source := mem_chart_source _ _
  letI : Bundle.RiemannianBundle (fun x : M => TangentSpace I₀ x) := hg.tangentMetric
  letI := tangent_finite I₀ p
  let L := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ (TangentSpace I₀ p))
    (finCongr (tangent_finrank (I := I₀) p).symm)
  let A := L.toContinuousLinearEquiv.trans (differential hξ hp)
  let χ := ξ.trans A.symm.toHomeomorph.toOpenPartialHomeomorph
  have hχ : χ ∈ maximalAtlas I₀ ∞ M := by
    apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
    exact ⟨A.symm.contDiff.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hξ).mono fun _ hz => hz.1),
      (contMDiffOn_symm_of_mem_maximalAtlas hξ).comp A.contDiff.contMDiff.contMDiffOn
        (fun _ hz => hz.2)⟩
  have hx : p ∈ χ.source := ⟨hp,mem_univ _⟩
  have he : ξ ∘ χ.symm =ᶠ[𝓝 (χ p)] A :=
    (χ.open_target.eventually_mem (χ.map_source hx)).mono fun _ hy => ξ.right_inv hy.2
  refine ⟨χ,hχ,hx,fun v => ?_⟩
  rw [coefficients_transition hχ hx hξ hp,he.fderiv_eq (𝕜 := ℝ),A.hasFDerivAt.fderiv,
    coefficients_apply hξ hp]
  change g p ((differential hξ hp).symm (differential hξ hp (L v)))
    ((differential hξ hp).symm (differential hξ hp (L v))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have hv : 0 ≤ g p (L v) (L v) := by
    by_cases h : L v = 0
    · simp [h]
    · exact (hg.positive p _ h).le
  rw [← Real.sq_sqrt hv,← hg.tangent_norm,L.norm_map]

structure Patch (g : BilinearField 𝓘(ℝ,E) M) where
  χ : OpenPartialHomeomorph M E
  atlas : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M
  convex : Convex ℝ χ.target
  lower : ∀ y ∈ χ.target, ∀ v, ‖v‖^2 ≤ 2 * coefficients χ g y v v
  upper : ∀ y ∈ χ.target, ∀ v, coefficients χ g y v v ≤ 2 * ‖v‖^2

theorem patch (p : M) : ∃ C : Patch g, p ∈ C.χ.source := by
  obtain ⟨ξ,hξ,hp,he⟩ := normalized hg p
  let B := coefficients ξ g
  have hc : ContinuousAt B (ξ p) :=
    (hg.chart_metric hξ).smooth.continuousOn.continuousAt (ξ.open_target.mem_nhds (ξ.map_source hp))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ξ.open_target.mem_nhds (ξ.map_source hp))
      (hc.preimage_mem_nhds (ball_mem_nhds (B (ξ p)) (by norm_num : (0:ℝ) < 1/2))))
  let χ := (ξ.symm.restrOpen (ball (ξ p) r) isOpen_ball).symm
  have hχ : χ ∈ maximalAtlas I₀ ∞ M := by
    apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
    exact ⟨(contMDiffOn_of_mem_maximalAtlas hξ).mono fun _ hx => hx.1,
      (contMDiffOn_symm_of_mem_maximalAtlas hξ).mono fun _ hx => hx.1⟩
  have ht : χ.target = ball (ξ p) r := inter_eq_right.mpr (fun _ hz => (hsub hz).1)
  have h (y) (hy : y ∈ χ.target) (v : E) :
      |coefficients χ g y v v - ‖v‖^2| ≤ ‖v‖^2 / 2 := by
    have hh := (hsub (ht ▸ hy)).2
    have hv : ‖B y - B (ξ p)‖ < 1/2 := by
      rwa [← dist_eq_norm]
    have h' := (B y - B (ξ p)).le_opNorm₂ v v
    rw [sub_apply,sub_apply,Real.norm_eq_abs] at h'
    change |B y v v - ‖v‖^2| ≤ _
    have ha : B (ξ p) v v = ‖v‖^2 := he v
    rw [ha] at h'
    exact h'.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hv.le (norm_nonneg v)) (norm_nonneg v)).trans_eq (by ring))
  refine ⟨⟨χ,hχ,by rw [ht]; exact convex_ball _ _,?_,?_⟩,hp,mem_ball_self hr⟩
  · intro y hy v
    linarith [(abs_le.mp (h y hy v)).1]
  · intro y hy v
    linarith [(abs_le.mp (h y hy v)).2,sq_nonneg ‖v‖]

end Curvature.Sequence.DistanceCutoffs
