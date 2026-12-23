import Curvature.Optical.HessianProjection.Slab
import Curvature.Optical.PhaseSlab.Expansion

/-!
# Trace amplitudes on a product slab

For `st:fd143-1:trace-amplitudes` and `st:fm137-1:physical-cap-input`. The amplitude
`χ₀ τ (b - 1)^p` of a positive phase is jointly smooth, since `τ` and the null lapse `b` are. It
vanishes on a relatively open set off the support of `χ₀`, hence with all its derivatives. In an
orthonormal frame of the screen, `τ` is the trace of `st:A-exact:notation`.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere ChartPlane)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical
open Optical.PhaseSlab (tau ScreenFrame joint_b)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)
open Slab (side)

set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {J : Time.Domain} {D : NormalSlab J Space Space}
    (P : PositivePhase D ChartPlane (univ : Set Sphere)) (χ₀ : Event → ℝ) (p : ℕ)

/-- The trace amplitude `χ₀ τ (b - 1)^p`. -/
def traceAmplitude (q : Event) (θ : Sphere) : ℝ := χ₀ q * tau P q θ * (P.b q θ - 1) ^ p

variable {χ₀}

/-- A smooth function on the slab is a jointly smooth function of the point and the angle. -/
theorem slab_joint {f : Event → ℝ} (hf : ContDiffOn ℝ ∞ f (side J.carrier Space)) :
    P.JointFunction fun q _ => f q := fun χ hχ ψ hψ => by
  have h : ContDiffOn ℝ ∞ χ.symm χ.target :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)
  exact hf.comp ((contDiff_fst.comp contDiff_fst).contDiffOn.prodMk
    (h.comp (contDiff_snd.comp contDiff_fst).contDiffOn fun q hq => (mem_patchK.mp hq.1).2))
      fun q hq => ⟨(mem_patchK.mp hq.1).1,mem_univ _⟩

/-- The trace amplitudes are jointly smooth, the time faces included. -/
theorem traceAmplitude_joint (h : ContDiffOn ℝ ∞ χ₀ (side J.carrier Space)) :
    P.JointFunction (traceAmplitude P χ₀ p) := fun χ hχ ψ hψ =>
  ((slab_joint P h χ hχ ψ hψ).mul (PhaseSlab.joint_tau P χ hχ ψ hψ)).mul
    (((joint_b (P := P) χ hχ ψ hψ).sub contDiffOn_const).pow p)

/-- Off the support of `χ₀` the amplitude vanishes with all its spacetime derivatives. -/
theorem traceAmplitude_jets {K₀ : Set Space} (hK : IsClosed K₀)
    (hs : ∀ q ∈ side J.carrier Space, q.2 ∉ K₀ → χ₀ q = 0) (θ : Sphere) {q : Event}
    (hq : q ∈ side J.carrier Space) (hq' : q.2 ∉ K₀) : traceAmplitude P χ₀ p q θ = 0 ∧
      ∀ k, iteratedFDerivWithin ℝ k (fun q => traceAmplitude P χ₀ p q θ)
        (side J.carrier Space) q = 0 := by
  have h : (fun q => traceAmplitude P χ₀ p q θ) =ᶠ[𝓝[side J.carrier Space] q] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((hK.isOpen_compl.preimage continuous_snd).mem_nhds hq')] with z hz hz'
    rw [traceAmplitude,hs z hz hz',zero_mul,zero_mul]
  refine ⟨h.self_of_nhdsWithin hq,fun k => ?_⟩
  rw [h.iteratedFDerivWithin_eq (h.self_of_nhdsWithin hq) k,iteratedFDerivWithin_fun_zero]
  rfl

/-! ### The geometry of the null setting -/

/-- The expansion of the null setting is the trace of `χ` over the screen. -/
theorem null_tau (θ : Sphere) (q : J × Space) :
    (nullSetting P θ).tau q = tau P (incl q) θ := by
  let h := nullSetting P θ
  letI := tangent_finite A q
  have hd : finrank ℝ (h.screen q).plane = 2 := by
    have h' := (h.screen_valid q).finrank_plane
    have h₄ : finrank ℝ (TangentSpace A q) = 4 := h.toTemporalSlab.dimension
    rwa [h₄] at h'
  obtain ⟨e,he⟩ := exists_ortho_frame (B := (h.screen q).gamma)
    (fun u v => (h.screen_valid q).symm u v) (h.screen_valid q).positive hd
  have hg (X Y : TangentSpace A q) :
      (slabMetric D).field q X Y = D.metric (incl q) (dι q X) (dι q Y) :=
    SlabMetric.field_apply (P := slabMetric D) X Y
  have hs : ScreenFrame P (incl q) θ fun B => dι q (e B).val := by
    refine ⟨fun B => ⟨?_,?_⟩,fun B C => ?_⟩
    · have h₁ : (slabMetric D).field q (h.T q) (e B).val = 0 := (e B).property.1
      rw [h.metric.symm,hg,null_T] at h₁
      exact h₁
    · have h₁ : (slabMetric D).field q (h.N q) (e B).val = 0 := (e B).property.2
      rw [h.metric.symm,hg,null_N] at h₁
      exact h₁
    · exact (hg _ _).symm.trans (he B C)
  rw [HessianProjection.tau_trace h q he,hs.tau (incl_mem q).1 (mem_univ θ)]
  exact Finset.sum_congr rfl fun B _ => (related P θ q).2.chi _ _

/-- The optical family of any product `[0,S] × ℝ³` with a positive phase is a family in the sense
of `st:A-exact:notation`. -/
theorem product_family {S : ℝ} (hS : 0 < S)
    {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}
    (P : PositivePhase D ChartPlane (univ : Set Sphere)) :
    HessianProjection.Family (V := Space) A (slabMetric D).field hS
      (cutClock (Time.Domain.closedInterval hS)) (fun _ => Space) slice (lift P) where
  slab := (slabMetric D).temporal
  clock := cut_clock
  smooth := lift_smooth P
  optical θ q := by
    have h := null_optical P θ q
    rw [Coarea.NullSetting.b,inv_inv] at h
    exact h
  positive θ q := by
    rw [lift_time]
    exact inv_pos.mpr (P.b_pos (incl_mem q).1 (mem_univ θ))

end Curvature.Aggregation.CapInputs
