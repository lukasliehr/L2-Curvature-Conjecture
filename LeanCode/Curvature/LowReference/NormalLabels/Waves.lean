import Curvature.LowReference.NormalLabels.Charts
import Curvature.LowReference.NormalLabels.Inputs

/-!
# The wave record and the slice charts of the normalized product

For `st:fd180-5:labels`. A normal record at the choices of `st:fd180-5:choices` with
`max(η,β) ≤ δ_pre` carries the wave record of `st:fd180-1:wave-record` at `(K_W m,β,η_*)`, with the
constants `C_H,C₄` and the cap threshold `θ_cap` of the choices. For both signs the slice chart
`(u_σ,d_ωu_σ)` is a diffeomorphism onto `ℝ ⊕ T*_ω𝕊²` with comparison two, and
`|b_σ-1| + |d_ωb_σ| + ‖G_σ-g_{𝕊²}‖ ≤ 128C_ray η ≤ 1/128`.
-/

open MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ENNReal ContDiff Manifold
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.NormalRecord.PrefixParameters.Admissible

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Initial.Annulus (Parameters)
open Optical (PhaseSpace)
open Optical.NormalData (Sign Ψ)
open Optical.NormalizedPhase (AngularBasis roundLabel)
open Strategy.NormalGraph (prefixConstant)
open Strategy.Provisional

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {V : PrefixParameters p} (h : V.Admissible.{u}) {ε : ℝ} (N : Record.{u} V.multipliers ε)
    (hδ : max N.q.η N.q.β ≤ V.δpre)
include h hδ

/-- The angular estimates at `h_ray = C_ray η` on the normal product. -/
theorem angular_estimates : ∃ F : FaceRecords V.common.optical.faces (h.provisional N hδ),
    AngularEstimates ((h.provisional N hδ).uniformDatum F.normal.comparison)
      (h.provisional N hδ).plusSeed (V.common.Cray * N.q.η) := by
  obtain ⟨-,R,-⟩ := h.qualitative N hδ fun _ ν =>
    (stdOrthonormalBasis ℝ (planeAt ν)).reindex (finCongr (Angular.planeAt_finrank ν))
  obtain ⟨F,-,hF,-⟩ := h.face_records N hδ R
  exact ⟨F,hF⟩

/-- `128C_ray η ≤ 1/128`. -/
theorem ray_le : 128 * V.common.Cray * N.q.η ≤ 1/128 := (h.tests N.scale rfl hδ).2.2.2.2.2

/-- For each sign and every time the slice chart `(u_σ,d_ωu_σ)` is a diffeomorphism onto
`ℝ ⊕ T*_ω𝕊²`, with comparison two and with the metric error `128C_ray η`. -/
theorem slice_chart (σ : Sign) (θ : Sphere) {t : ℝ} (ht : t ∈ Icc 0 N.S) :
    ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ,
      (∀ x, e x = WithLp.toLp 2
        (N.phases.u σ (t,x,θ),angularD (fun ν => N.phases.u σ (t,x,ν)) θ)) ∧
      (∀ y Y, 2⁻¹ * ‖Y‖^2 ≤
          N.datum.framed.g (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ∧
        N.datum.framed.g (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ≤
          2 * ‖Y‖^2) ∧
      ∀ y Y Z, |N.datum.framed.g (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Z) -
        roundLabel Y Z| ≤ 128 * V.common.Cray * N.q.η * ‖Y‖ * ‖Z‖ := by
  obtain ⟨F,H⟩ := h.angular_estimates N hδ
  have hr := h.ray_le N hδ
  obtain ⟨e,he,h₂,hm⟩ := H.signed_comparison σ θ ht (by rw [← mul_assoc]; linarith)
  refine ⟨e,fun x => congrFun he x,h₂,fun y Y Z => ?_⟩
  rw [mul_assoc 128]
  exact hm y Y Z

/-- `|b_σ-1| + |d_ωb_σ| + ‖G_σ-g_{𝕊²}‖ ≤ 128C_ray η` on the closed slab. -/
theorem angular_defect (σ : Sign) {z : ℝ × Space} (hz : z.1 ∈ Icc 0 N.S) (θ : Sphere) :
    |N.phases.nullLapse σ z θ - 1| + ‖angularD (N.phases.nullLapse σ z) θ‖ +
      ‖N.phases.normalGram σ z θ - innerSL ℝ‖ ≤ 128 * V.common.Cray * N.q.η := by
  obtain ⟨F,H⟩ := h.angular_estimates N hδ
  have hb : N.phases.nullLapse σ z = N.datum.geometry.transported.b σ z := funext fun ν =>
    N.phases.nullLapse_eq σ N.length.2 N.datum.geometry.vacuum N.datum.geometry.maximal hz ν
  have hG : N.phases.normalGram σ z θ = angularGram N.datum.geometry.transported σ z θ :=
    N.phases.normalGram_eq σ N.length.2 N.datum.geometry.vacuum N.datum.geometry.maximal hz θ
  rw [hb,hG,mul_assoc 128]
  exact H.pointwise σ z hz θ

/-- In particular `|b_σ-1| ≤ 1/128` on the closed slab. -/
theorem null_defect (σ : Sign) {z : ℝ × Space} (hz : z.1 ∈ Icc 0 N.S) (θ : Sphere) :
    |N.phases.nullLapse σ z θ - 1| ≤ 1/128 := by
  have h₁ := norm_nonneg (angularD (N.phases.nullLapse σ z) θ)
  have h₂ := ContinuousLinearMap.opNorm_nonneg (N.phases.normalGram σ z θ - innerSL ℝ)
  linarith [h.angular_defect N hδ σ hz θ,h.ray_le N hδ]

/-- The wave record at the numbers `K_W`, `η_*`, `C_H`, `C₄` of item 2 and the threshold `θ_cap`. -/
theorem wave_record : WaveRecord (h.ceilings.wave h.common) N := by
  obtain ⟨-,-,h₀,hw,hc,-⟩ := h.tests N.scale rfl hδ
  have H := h.optical_conclusions N hδ
  obtain ⟨h₂,h₄⟩ := h.common.optical.trace_bounds H
  obtain ⟨F,hE⟩ := h.angular_estimates N hδ
  have hr := h.ray_le N hδ
  have hr' : 128 * (V.common.Cray * N.q.η) ≤ 1/2 := by rw [← mul_assoc]; linarith
  exact {
    size := ((le_max_left _ _).trans h₀).trans h.ceilings.optical_le.1
    cap := ((N.sizes.2.1.trans N.sizes.2.2.1).trans (N.q.ε_le_m.trans N.q.m_le_η)).trans hc
    weight := hw
    charts := fun σ t θ => N.phases.optical_chart σ N.length.2 N.datum.geometry.vacuum
      N.datum.geometry.maximal hE hr' t θ
    null_lapse := fun σ q θ => by
      have hz : (Optical.NormalizedPhase.Interval.incl q).1 ∈ Icc 0 N.S := q.1.property
      have hb := (N.phases.strichartz_b σ N.length.2 N.datum.geometry.vacuum
        N.datum.geometry.maximal q θ).trans (N.phases.nullLapse_eq σ N.length.2
          N.datum.geometry.vacuum N.datum.geometry.maximal hz θ).symm
      exact (congrArg (fun b : ℝ => |b - 1|) hb).trans_le (h.null_defect N hδ σ hz θ)
    dispersive := H.dispersive
    aligned := H.aligned
    sections := h₂
    faces := h₄
    wave := H.wave }

end Curvature.NormalRecord.PrefixParameters.Admissible
