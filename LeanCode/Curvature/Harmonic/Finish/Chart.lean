import Curvature.Harmonic.Finish.Chart.Bounds
import Curvature.Harmonic.GluedMetric.Charts
import Curvature.Harmonic.MetricChange.Norms

/-!
# The corrected harmonic chart on the prescribed ball

Final step of `st:fd019-3:finish-chart`. Restrict the Euclidean correction
to the exact image of the intrinsic ball. The resulting inverse is used
both for the metric estimate and for the metric of the composed chart.
The construction is confined to the component of the centre.
-/

open Filter Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Finish

open MetricChange (changed targetSize targetSize_congr)
open RicciCoordinates (part flux)

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {x : OpenPartialHomeomorph M X}
    {p : M} {ε : ℝ} {Y : X → X} {ψ χ : OpenPartialHomeomorph X X}

private theorem initial_source (ht : x.target = ball 0 4)
    (hin : hg.spatialBall p (5/2) ⊆ x.symm '' ball 0 3) :
    hg.spatialBall p (5/2) ⊆ x.source ∧ x '' (hg.spatialBall p (5/2)) ⊆ ball 0 3 := by
  have h (q) (hq : q ∈ hg.spatialBall p (5/2)) : q ∈ x.source ∧ x q ∈ ball 0 3 := by
    obtain ⟨y,hy,rfl⟩ := hin hq
    have hy' : y ∈ x.target := ht.symm.subset (ball_subset_ball (by norm_num) hy)
    exact ⟨x.map_target hy',by rwa [x.right_inv hy']⟩
  exact ⟨fun q hq => (h q hq).1,image_subset_iff.mpr fun q hq => (h q hq).2⟩

/-- After restriction, the source contains exactly the coordinates of
the desired metric ball. The remaining three clauses are the domain
and inverse hypotheses of the metric-change estimate. -/
theorem restrict_chart [T2Space M] (ht : x.target = ball 0 4)
    (hin : hg.spatialBall p (5/2) ⊆ x.symm '' ball 0 3)
    (hψ : ψ.source = ball 0 3) (he : EqOn Y ψ ψ.source)
    (hi : ContDiffOn ℝ ∞ ψ.symm ψ.target) :
    ∃ χ : OpenPartialHomeomorph X X, χ.source = x '' (hg.spatialBall p (5/2)) ∧
      χ.source ⊆ ball 0 3 ∧ EqOn Y χ χ.source ∧ ContDiffOn ℝ ∞ χ.symm χ.target := by
  obtain ⟨hx,hd⟩ := initial_source hg ht hin
  have ho := x.isOpen_image_of_subset_source (hg.isOpen_spatialBall p (5/2)) hx
  exact ⟨ψ.restrOpen _ ho, inter_eq_right.mpr (hd.trans hψ.symm.subset),
    fun _ hy => hd hy.2, fun _ hy => he hy.1, hi.mono fun _ hy => hy.1⟩

omit [IsManifold I ∞ M] in
private theorem target_matrix (hx : x ∈ maximalAtlas I ∞ M)
    (hz : x.trans χ ∈ maximalAtlas I ∞ M) :
    EqOn (metricMatrix (x.trans χ) g) (changed (metricMatrix x g) χ.symm) (x.trans χ).target := by
  intro y hy
  have hm := metricMatrix_changed hx hz g hy ((x.trans χ).map_target hy).1
  have he : x ∘ (x.trans χ).symm =ᶠ[𝓝 y] χ.symm := by
    filter_upwards [(x.trans χ).open_target.mem_nhds hy] with u hu
    exact x.right_inv hu.2
  rw [hm, changed, changed]
  unfold MetricChange.jac
  rw [he.fderiv_eq,he.eq_of_nhds]

/-- Pull the corrected scalar equations back to the manifold and
check the harmonic chart contract on the same restricted domain. -/
theorem harmonic_chart [T2Space M] (hx : x ∈ maximalAtlas I ∞ M)
    (hp : p ∈ x.source) (hx₀ : x p = 0) (ht : x.target = ball 0 4)
    (hin : hg.spatialBall p (5/2) ⊆ x.symm '' ball 0 3)
    (hε : ε ∈ Ioc (0:ℝ) LimitNotation.ε₁) (hY : ContDiffOn ℝ ∞ Y (ball 0 3)) (hy : Y 0 = 0)
    (hdiv : ∀ i : Fin 3, ∀ y ∈ ball 0 3, (∑ a, part a (fun z =>
      ∑ b, flux (metricMatrix x g) a b z * part b (fun t => Y t i) z) y) = 0)
    (hs : χ.source = x '' (hg.spatialBall p (5/2))) (hsub : χ.source ⊆ ball 0 3)
    (he : EqOn Y χ χ.source) (hi : ContDiffOn ℝ ∞ χ.symm χ.target)
    (hsmall : targetSize χ.target (changed (metricMatrix x g) χ.symm - 1) ≤
      ENNReal.ofReal (threshold ε)) :
    ∃ z, IsHarmonicChart hg p (5/2) ε z := by
  let z := x.trans χ
  have hsrc := (initial_source hg ht hin).1
  have hzs : z.source = hg.spatialBall p (5/2) := by
    refine Subset.antisymm ?_ fun _ hq => ⟨hsrc hq, hs.symm.subset (mem_image_of_mem x hq)⟩
    intro q hq
    obtain ⟨r,hr,hxr⟩ := hs.subset hq.2
    exact (x.injOn (hsrc hr) hq.1 hxr) ▸ hr
  have hzt : z.target = χ.target := by
    apply inter_eq_left.mpr
    intro y hy'
    exact ht.symm.subset (ball_subset_ball (by norm_num) (hsub (χ.map_target hy')))
  have hza : z ∈ maximalAtlas I ∞ M := by
    apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
    have hc : ContDiffOn ℝ ∞ χ χ.source := (hY.mono hsub).congr he.symm
    exact ⟨(contMDiffOn_iff_contDiffOn.mpr hc).comp
      ((contMDiffOn_of_mem_maximalAtlas hx).mono fun _ hq => hq.1) (fun _ hq => hq.2),
      (contMDiffOn_symm_of_mem_maximalAtlas hx).comp
        ((contMDiffOn_iff_contDiffOn.mpr hi).mono fun _ hq => hq.1) (fun _ hq => hq.2)⟩
  have hc : z p = 0 := by
    have hp' : p ∈ hg.spatialBall p (5/2) := by
      letI := hg.emetric
      change edist p p < ENNReal.ofReal (5/2)
      rw [edist_self]
      positivity
    have hpz : p ∈ z.source := ⟨hp,hs.symm.subset (mem_image_of_mem x hp')⟩
    exact (he hpz.2).symm.trans ((congrArg Y hx₀).trans hy)
  refine ⟨z,harmonic_of_size hg hza hε hzs hc ?_ ?_⟩
  · intro i q hq
    have ht' : (fun r => z r i) ∘ x.symm =ᶠ[𝓝 (x q)] (fun y => Y y i) := by
      filter_upwards [x.open_target.mem_nhds (x.map_source hq.1),χ.open_source.mem_nhds hq.2]
        with y hym hy'
      change χ (x (x.symm y)) i = Y y i
      rw [x.right_inv hym,he hy']
    rw [← laplace_chart hg hx hq.1 z.open_source (coordinate_smooth hza i) hq,laplace_local ht']
    rw [RicciCoordinates.laplace,hdiv i (x q) (hsub hq.2),mul_zero]
  · have hm : EqOn (metricMatrix z g - 1) (changed (metricMatrix x g) χ.symm - 1) z.target :=
      fun _ hq => congrArg (· - 1) (target_matrix hx hza hq)
    rwa [targetSize_congr z.open_target hm,hzt]

end Curvature.Harmonic.Finish
