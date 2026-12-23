import Curvature.Aggregation.AssembledError.Exponential
import Curvature.Aggregation.SpectralPoint
import Curvature.Optical.Lapse.FixedExterior.Joint

/-!
# Phase operators with smooth amplitudes

For `st:fm147-1:classical-moment`. The operator `A_a q = ∫ e^{iλu} a q dξ` has an amplitude with
values in a complex normed space, for example scalars or complex covectors, and the integrand is
zero at zero frequency. For a jointly smooth phase and an amplitude which is continuous in the
angle the integral is absolute for every q in `L¹`, and it depends only on the class of q. The
spacetime differentials at a fixed angle are continuous in the angle.
-/

open Filter Manifold MeasureTheory Metric Set IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Angular (ChartPlane Sphere)
open Initial.Differentiate (unit unit_measurable)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab (diff)
open Optical.ClosedData (coords)
open Optical.Lapse.FixedExterior (JointOn)
open Optical.Slab (SmoothParam coord side)
open Optical.SlabCalculus (Regular first region region_unique)
open Restart.Completed.Annular (integrand phaseIntegral waveIntegral waveIntegral_eq)
open Sobolev (Domain)

section Operator

variable {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {u : ℝ × M × Sphere → ℝ}
    {f g : Domain 3 → ℂ}

/-- The operator `A_a q (t,x) = ∫ e^{iλu(t,x,ω)} a(t,x,ω) q(ξ) dξ` with zero integrand at zero
frequency. -/
def phaseOperator (u : ℝ × M × Sphere → ℝ) (a : ℝ × M × Sphere → V) (q : Domain 3 → ℂ)
    (p : ℝ × M) : V :=
  Spectral.synthesis (fun θ => u (p.1,p.2,θ)) (fun θ => a (p.1,p.2,θ)) q

/-- The operator does not depend on the representative. -/
theorem phaseOperator_congr (a : ℝ × M × Sphere → V) (h : f =ᵐ[volume] g) :
    phaseOperator u a f = phaseOperator u a g :=
  funext fun _ => Spectral.synthesis_congr _ _ h

theorem integrand_scalar (φ : Sphere → ℝ) (a : Sphere → ℂ) (g : Domain 3 → ℂ) (ξ : Domain 3) :
    Spectral.integrand φ a g ξ = if ξ = 0 then 0 else
      Complex.exp (Complex.I * (‖ξ‖:ℂ) * (φ (unit ξ) : ℂ)) * a (unit ξ) * g ξ := by
  by_cases hξ : ξ = 0
  · rw [if_pos hξ,hξ,Spectral.integrand_origin]
  · rw [if_neg hξ,Spectral.integrand_apply _ _ _ hξ,smul_eq_mul,Complex.ofReal_mul,← mul_assoc]
    ring

/-- For scalar amplitudes this is the phase integral. -/
theorem phaseOperator_scalar (a : ℝ × M × Sphere → ℂ) (g : Domain 3 → ℂ) :
    phaseOperator u a g = phaseIntegral (joined u) (joined a) g :=
  funext fun _ => integral_congr_ae (.of_forall fun ξ => integrand_scalar _ _ g ξ)

/-- The half-wave is the operator with unit amplitude. -/
theorem halfWave_operator (f : Domain 3 → ℂ) :
    halfWave u f = phaseOperator u (fun _ => (1:ℂ)) f := by
  rw [phaseOperator_scalar,halfWave,waveIntegral_eq]
  rfl

/-- The integrals are absolute for continuous amplitudes on the sphere. -/
theorem synthesis_integrable {φ : Sphere → ℝ} (hφ : Continuous φ) {a : Sphere → V}
    (ha : Continuous a) (hf : Integrable f volume) :
    Integrable (Spectral.integrand φ a f) volume := by
  classical
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
  let k : Domain 3 → V := fun ξ => if ξ = 0 then 0 else
    Complex.exp (Complex.I * ↑(‖ξ‖ * φ (unit ξ))) • a (unit ξ)
  have hk : StronglyMeasurable k := by
    refine StronglyMeasurable.ite (measurableSet_singleton _) stronglyMeasurable_const ?_
    exact (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (measurable_norm.mul (hφ.measurable.comp unit_measurable))))).stronglyMeasurable.smul
        (ha.stronglyMeasurable.comp_measurable unit_measurable)
  have hb (ξ : Domain 3) : ‖k ξ‖ ≤ max C 0 := by
    change ‖if ξ = 0 then (0:V) else _‖ ≤ _
    split_ifs
    · rw [norm_zero]
      exact le_max_right _ _
    · rw [norm_smul,Spectral.phase_norm,one_mul]
      exact (hC _ (mem_univ _)).trans (le_max_left _ _)
  refine (hf.smul_bdd (max C 0) hk.aestronglyMeasurable (.of_forall hb)).congr
    (.of_forall fun ξ => ?_)
  change f ξ • (if ξ = 0 then (0:V) else _) = _
  by_cases hξ : ξ = 0
  · rw [if_pos hξ,smul_zero,hξ,Spectral.integrand_origin]
  · rw [if_neg hξ,Spectral.integrand_apply _ _ _ hξ,smul_smul,mul_comm]

theorem smul_continuous {c : Sphere → ℂ} {a : Sphere → V} (hc : Continuous c)
    (ha : Continuous a) : Continuous fun θ => c θ • a θ := hc.smul ha

/-- The integral of a combination of two integrands. -/
theorem synthesis_combine {φ : Sphere → ℝ} {a b : Sphere → V}
    (h₁ : Integrable (Spectral.integrand φ a f) volume)
    (h₂ : Integrable (Spectral.integrand φ b g) volume) (c : ℂ) :
    ∫ ξ, (Spectral.integrand φ a f ξ + c • Spectral.integrand φ b g ξ) =
      Spectral.synthesis φ a f + c • Spectral.synthesis φ b g := by
  rw [Spectral.synthesis,Spectral.synthesis,← integral_smul]
  exact integral_add h₁ (h₂.smul c)

end Operator

section Slab

variable {J : Time.Domain} {E M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ × M × Sphere → F}
    (hu : SmoothParam (E × ChartPlane) J.carrier u) {p : ℝ × M}

/-- The spacetime differential of a function of the event and the angle, at a fixed angle. -/
def angleDiff (J : Time.Domain) (u : ℝ × M × Sphere → F) (q : ℝ × M × Sphere) :
    ℝ × E →L[ℝ] F := diff J (fun p => u (p.1,p.2,q.2.2)) (q.1,q.2.1)

include hu

theorem param_jointOn {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) :
    JointOn (region J χ) fun z : (ℝ × E) × Sphere => u (z.1.1,χ.symm z.1.2,z.2) := by
  intro q hq
  obtain ⟨r,hr,V,hV,he⟩ := slab_extension hu hχ hq.1
  refine (hV q).contMDiffWithinAt.congr_of_eventuallyEq ?_
    (he q.1 hq.1 (mem_closedBall_self hr.le) q.2).symm
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((isOpen_ball.preimage continuous_fst).mem_nhds (mem_ball_self hr))] with w hw hw'
  exact (he w.1 hw.1 (ball_subset_closedBall hw') w.2).symm

omit [FiniteDimensional ℝ E] in
theorem param_continuous (hp : p.1 ∈ J.carrier) : Continuous fun θ => u (p.1,p.2,θ) :=
  (SmoothParam.spatial_prod (E := E) (F := ChartPlane) hu hp).continuous.comp
    (Continuous.prodMk_right p.2)

/-- The spacetime differential at a fixed angle is continuous in the angle. -/
theorem angleDiff_continuous (hp : p.1 ∈ J.carrier) :
    Continuous fun θ => angleDiff (E := E) J u (p.1,p.2,θ) := by
  have hz := preferred_region (E := E) hp
  have h := ((param_jointOn hu (chart_mem_maximalAtlas p.2)).within region_unique).continuousOn
  have h₁ := h.comp_continuous (f := fun θ : Sphere => (coords (chartAt E p.2) p,θ))
    (Continuous.prodMk_right _) fun θ => ⟨hz,mem_univ θ⟩
  exact h₁.congr fun θ => first_preferred (E := E) (fun q : ℝ × M => u (q.1,q.2,θ)) hp

end Slab
end Curvature.Aggregation.AssembledError
