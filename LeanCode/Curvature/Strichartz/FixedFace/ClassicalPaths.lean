import Curvature.ProductSlab.Completed.WaveBounds
import Curvature.Strichartz.FixedFace.Arrays
import Curvature.Strichartz.FixedFace.Classical

/-!
# Sources and faces of completed paths with smooth representatives

For `st:strichartz-energy-bridge:completed-wave:annular`. If the slices of a source path are those
of a smooth function on the closed strip, `J₀` is at most `(2|I|)^{1/2}` times its norm in
`L²(dV)`, and `J_*` is the norm of the classical spatial differential. If the position of a wave in
`C(I;E₀)` is a smooth function on interior tests, the face norms are those of the classical
derivatives. The arrays of a smooth function on the strip are given by its normal derivative and
its wave operator in the coordinates.
-/

open Filter MeasureTheory Module Set TopologicalSpace Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strichartz.FixedFace

open Angular (Space)
open Optical.NormalizedPhase.Interval
open ProductSlab (Data Framed Window CommonChart Face stripTime SumForcing HomForcing openStrip
  openStrip_subset stripDist WaveEquation energyPosition energyVelocity energy_cauchy energy_fields
  smooth_curve curveFaces_eq first_pair herm gradLen strip_scalar)
open Restart.Completed (HomOne Square Energy Graph differential leafVolume leafVolume_ac length
  ofFunction)
open Wave.Normal (strip)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {D : Data S} {W : Window S} {lam K : ℝ} {f : ℝ × Space → ℂ}
  (hf : ContDiffOn ℝ ∞ f (strip W.a W.b))
include hf

section Arrays

theorem strip_parts : SmoothParts A (f ∘ incl : W.J × Space → ℂ) :=
  ⟨strip_scalar (Framed.strip_parts hf).1,strip_scalar (Framed.strip_parts hf).2⟩

/-- `TU = n⁻¹∂_tU` in the coordinates. -/
theorem partial_time (hc : D.Cut W lam K) (q : W.J × Space) :
    partialD (D.setting W) (f ∘ incl) 0 q = hc.normal.vel f (incl q) := by
  have h := partialD_parts (D.setting W) ((strip_parts hf).mdifferentiable q) 0
  exact Complex.ext (h.1.trans (congrFun (hc.T_parts hf).1 q))
    (h.2.trans (congrFun (hc.T_parts hf).2 q))

/-- The wave operator in the coordinates. -/
theorem box_wave (hc : D.Cut W lam K) (q : W.J × Space) :
    boxD (D.setting W) (f ∘ incl) q = hc.normal.wave f (incl q) := hc.complexBox_incl hf q

/-- The length `|df|` is the length of the array of frame derivatives. -/
theorem herm_first (q : W.J × Space) :
    herm (gradLen (D.setting W)) (f ∘ incl : W.J × Space → ℂ) q =
      √(∑ i, ‖D.frameD i f (incl q)‖ ^ 2) := by
  obtain ⟨t,x⟩ := q
  rw [D.herm_grad hf t x,D.leaf_eq W t,← slopeLen_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [← D.legAt_incl W i t x,
    ← D.frameD_slice ((Framed.strip_slice hf t).differentiable (by simp) x) i]
  rfl

theorem herm_first_continuous :
    Continuous (herm (gradLen (D.setting W)) (f ∘ incl : W.J × Space → ℂ)) := by
  rw [funext (herm_first (D := D) hf)]
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    ((Framed.frameD_smooth (D := D.toFramed) hf i).continuousOn.comp_continuous incl_continuous
      incl_mem).norm.pow 2)

end Arrays

section Sources

/-- `J₀(F) ≤ (2|I|)^{1/2}‖F‖_{L²(dV)}`. -/
theorem sumNorm_class (hc : D.Cut W lam K) {P : ℝ → Square ℂ}
    (hP : ∀ᵐ t : W.J ∂W.dt, (P t : Space → ℂ) =ᵐ[volume] fun x => f (t,x)) :
    D.sumNorm W P ≤ ENNReal.ofReal √(2 * (W.b - W.a)) *
      D.total W 2 (f ∘ incl : W.J × Space → ℂ) := by
  have h₁ : D.sumNorm W P =
      ∫⁻ t : W.J, eLpNorm (fun x => (f ∘ incl) (t,x)) 2 (D.μ (D.time W t)) ∂W.dt := by
    rw [Framed.sumNorm,← W.lintegral_dt]
    refine lintegral_congr_ae ?_
    filter_upwards [hP] with t ht
    rw [← D.volume_form W t,← D.leaf_eq W t]
    exact eLpNorm_congr_ae (leafVolume_ac.ae_le ht)
  have h := time_bound hc (hf.continuousOn.comp_continuous incl_continuous incl_mem)
    W.lt.le Subset.rfl
  have e₁ : {t : W.J | t.val ∈ Icc W.a W.b} = univ := eq_univ_of_forall fun t => t.2
  have e₂ : {q : W.J × Space | q.1.val ∈ Icc W.a W.b} = univ := eq_univ_of_forall fun q => q.1.2
  rw [e₁,e₂,Measure.restrict_univ,Measure.restrict_univ] at h
  exact h₁.trans_le h

/-- `J_*(F) = ‖dF‖_{L²(dV)}` with the classical differential. -/
theorem homNorm_class {P : ℝ → HomOne}
    (hP : ∀ᵐ t : W.J ∂W.dt, ((P t).value : Space → ℂ) =ᵐ[volume] fun x => f (t,x)) :
    D.homNorm W P = D.total W 2 (herm (gradLen (D.setting W)) (f ∘ incl : W.J × Space → ℂ)) := by
  refine Framed.sq_inj ?_
  rw [Framed.homNorm_sq,← W.lintegral_dt,
    D.total_square W (herm_first_continuous hf).measurable.enorm]
  refine lintegral_congr_ae ?_
  filter_upwards [hP] with t ht
  rw [Framed.homSlice,← D.volume_form W t,← D.leaf_eq W t]
  refine lintegral_congr_ae (leafVolume_ac.ae_le ?_)
  filter_upwards [smooth_differential (Framed.strip_slice hf t) ht] with x hx
  change ENNReal.ofReal (D.lapseAt (t,x)) * ‖length (D.leaf t x) (differential (P t) x)‖ₑ ^ 2 = _
  rw [hx,mul_comm,← D.lapseAt_eq W (t,x)]
  exact congrArg (fun v : ℝ => ‖v‖ₑ ^ 2 * ENNReal.ofReal (D.lapseAt (t,x)))
    (D.herm_grad hf t x).symm

end Sources

/-- The face derivatives of a wave in `C(I;E₀)` whose position is a smooth function on interior
tests are the classical ones almost everywhere. -/
theorem faces_class {Λ ε M η : ℝ} (hc : CommonChart D W Λ K ε M η) {F : SumForcing W.a W.b}
    {y : C(Icc W.a W.b, Energy)}
    (e : WaveEquation hc.cut.normal (energyPosition W.lt.le y) (energyVelocity W.lt.le y)
      fun t => F t)
    (hy : stripDist W.a W.b (energyPosition W.lt.le y) =
      ofFunction volume (openStrip W.a W.b) f) :
    D.positionFaces W y = D.firstFaces W (f ∘ incl : W.J × Space → ℂ) := by
  obtain ⟨φ,w,g,r⟩ := energy_fields W.lt.le y
  have hU : ContDiffOn ℝ ∞ f (openStrip W.a W.b) := hf.mono openStrip_subset
  have hl := ((energy_cauchy (η := ⟨1,one_pos,le_rfl⟩) W.lt.le y).waveCurve
    (N := hc.cut.normal) e.time).position
  have he := smooth_curve hl r.position hU hy
  rw [first_pair hf hc.cut,Data.positionFaces,curveFaces_eq fun _ => r.position]
  refine iSup_congr fun H => ?_
  obtain ⟨U,V,p,-⟩ := hc.position_pairs e r.position H
  obtain ⟨h₁,h₂⟩ := p.classical (fun _ => hU) fun _ => he
  rw [p.norm_eq,eLpNorm_congr_ae h₁,eLpNorm_congr_ae h₂]

end Curvature.Strichartz.FixedFace
