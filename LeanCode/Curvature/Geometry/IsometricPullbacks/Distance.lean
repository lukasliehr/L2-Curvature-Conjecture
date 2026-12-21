import Curvature.Geometry.IsometricPullbacks.Metric
import Curvature.Harmonic.CompactBalls

/-!
# Length, distance, and completion under a metric diffeomorphism

For `st:fm208-1:isometric-pullbacks`, keep the full original path
subdivision, including zero speed at all breakpoints. The length
distance is allowed to be infinite across different components.
-/

open Filter Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.IsometricPullback

variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
    (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M N ∞) {r s : ℕ}
local notation "I" => 𝓘(ℝ,E)
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E) ∞ N]
    {g : BilinearField 𝓘(ℝ,E) M} {h : BilinearField 𝓘(ℝ,E) N}
    (hg : IsRiemannian 𝓘(ℝ,E) g) (hh : IsRiemannian 𝓘(ℝ,E) h)
    (he : inducedField 𝓘(ℝ,E) 𝓘(ℝ,E) e h = g)
open IsRiemannian
variable {x y : M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I ∞ N] in
def path (P : Admissible E x y) : Admissible E (e x) (e y) where
  curve := e ∘ P.curve
  continuous := e.continuous.comp_continuousOn P.continuous
  start := congrArg e P.start
  finish := congrArg e P.finish
  n := P.n
  cut := P.cut
  first := P.first
  last := P.last
  step := P.step
  smooth i hi := (e.contMDiff.of_le (by simp)).comp_contMDiffOn (P.smooth i hi)

include he

theorem speed (γ : ℝ → M) (t : ℝ) :
    hh.speed (e ∘ γ) t = hg.speed γ t := by
  rw [hh.speed_eq,hg.speed_eq,metric_apply e he]
  by_cases hd : MDifferentiableAt 𝓘(ℝ) I γ t
  · rw [mfderiv_comp _ (e.mdifferentiable (by simp) _) hd]
    rfl
  · have hn : ¬MDifferentiableAt 𝓘(ℝ) I (e ∘ γ) t := by
      intro h
      have hh := (e.symm.mdifferentiable (by simp) _).comp t h
      rw [show e.symm ∘ (e ∘ γ) = γ from funext fun _ => e.symm_apply_apply _] at hh
      exact hd hh
    simp only [mfderiv_zero_of_not_mdifferentiableAt hd,
      mfderiv_zero_of_not_mdifferentiableAt hn,zero_apply,map_zero]

theorem cutSpeed (P : Admissible E x y) : hh.cutSpeed (path e P) = hg.cutSpeed P := by
  funext t
  change (if t ∈ P.cuts then 0 else hh.speed (e ∘ P.curve) t) = _
  rw [speed e hg hh he]
  rfl

theorem length (P : Admissible E x y) : hh.length (path e P) = hg.length P := by
  rw [IsRiemannian.length,IsRiemannian.length,cutSpeed e hg hh he]

private theorem edist_le (x y : M) : hh.edist (e x) (e y) ≤ hg.edist x y := by
  rw [hg.edist_eq_iInf_length]
  refine le_iInf fun P => ?_
  rw [← length e hg hh he P]
  exact hh.edist_le_length _

theorem edist (x y : M) : hg.edist x y = hh.edist (e x) (e y) := by
  refine le_antisymm ?_ (edist_le e hg hh he x y)
  simpa only [e.symm_apply_apply] using edist_le e.symm hh hg (symm e he) (e x) (e y)

theorem ball (x : M) (r : ℝ) : e ⁻¹' hh.spatialBall (e x) r = hg.spatialBall x r := by
  ext y
  simp only [IsRiemannian.spatialBall,mem_preimage,mem_setOf_eq,edist e hg hh he]

theorem ball_image (x : M) (r : ℝ) : e '' hg.spatialBall x r = hh.spatialBall (e x) r := by
  rw [← ball e hg hh he]
  exact image_preimage_eq _ (show Function.Surjective e from e.surjective)

private theorem complete (hc : hh.LengthComplete) : hg.LengthComplete := by
  intro u hu
  obtain ⟨p,hp⟩ := hc (e ∘ u) (by
    intro ε hε
    obtain ⟨n,hn⟩ := hu ε hε
    exact ⟨n,fun i hi j hj => (edist e hg hh he (u i) (u j)).symm.trans_lt
      (hn i hi j hj)⟩)
  exact ⟨e.symm p,(e.symm.continuous.continuousAt.tendsto.comp hp).congr'
    (Eventually.of_forall fun i => e.symm_apply_apply (u i))⟩

theorem complete_iff : hg.LengthComplete ↔ hh.LengthComplete :=
  ⟨complete e.symm hh hg (symm e he),complete e hg hh he⟩

variable [T2Space M] [T2Space N]

include hg hh in
theorem component_iff (p x : M) :
    x ∈ connectedComponent p ↔ e x ∈ connectedComponent (e p) := by
  rw [← hg.edist_lt_top_iff,← hh.edist_lt_top_iff,edist e hg hh he]

include hg hh in
theorem component_image (p : M) : e '' connectedComponent p = connectedComponent (e p) := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  constructor
  · rintro ⟨y,hy,heq⟩
    obtain rfl : y = x := e.injective heq
    exact (component_iff e hg hh he p y).mp hy
  · exact fun hx => ⟨x,(component_iff e hg hh he p x).mpr hx,rfl⟩

def component (p : M) :
    letI := hg.componentMetric p
    letI := hh.componentMetric (e p)
    connectedComponent p ≃ᵢ connectedComponent (e p) := by
  letI := hg.componentMetric p
  letI := hh.componentMetric (e p)
  let f : connectedComponent p → connectedComponent (e p) :=
    fun z => ⟨e z,(component_iff e hg hh he p z).mp z.property⟩
  have hi : Isometry f := by
    refine Isometry.of_dist_eq fun a b => ?_
    change (hh.edist (e a) (e b)).toReal = (hg.edist a b).toReal
    rw [edist e hg hh he]
  refine ⟨Equiv.ofBijective f ⟨hi.injective,?_⟩,hi⟩
  intro z
  obtain ⟨x,hx,heq⟩ := (component_image e hg hh he p).symm.subset z.property
  exact ⟨⟨x,hx⟩,Subtype.ext heq⟩

theorem component_complete_iff (p : M) :
    (letI := hg.componentMetric p; CompleteSpace (connectedComponent p)) ↔
      (letI := hh.componentMetric (e p); CompleteSpace (connectedComponent (e p))) := by
  letI := hg.componentMetric p
  letI := hh.componentMetric (e p)
  exact (component e hg hh he p).completeSpace_iff

end Curvature.IsometricPullback
