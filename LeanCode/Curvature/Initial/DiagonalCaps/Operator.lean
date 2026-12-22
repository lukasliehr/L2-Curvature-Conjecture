import Curvature.Initial.DiagonalCaps.Area

/-!
# Cap synthesis and the two cap tests

Definition 62.7, (P5), (C1) and (C2). The operator has no prefactor.
Keeping the prefactor as an argument to the tests allows the same
operator to be used in the normalized tests of `st:fd084-1:cap-tests`.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.DiagonalCaps
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form)
open FIO (Scalar)
open Differentiate (unit)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

open Inversion (Amplitude)
open Angular (σ)
open Coarea.Polar (radial)
open ScalarAssembly

def pairing (G : Geometry) (F H : Ambient → ℂ) :=
  ∫ x, F x * star (H x) ∂G.volumeG

namespace Side

variable {A : Caps} (D : Side A) (G : Geometry) {b : Amplitude}

def T (b : Amplitude) (f : D.inputs) (x : Ambient) :=
  ∫ w, ray G.u b (D.rep f) x w ∂σ

def M := D.T G (fun _ => 1)

def traceNorm (b : Amplitude) :=
  ⨆ w ∈ D.cap, ⨆ s, eLpNorm (fun x : G.level w s => b (x.val,w)) 2 (G.area w s)

def output (scale : ℝ) (b : Amplitude) (f : D.inputs) :=
  eLpNorm (fun x => scale • D.T G b f x) 2 G.volumeG

def CapBound (scale C : ℝ) (b : Amplitude) : Prop :=
  ∀ f : D.inputs, D.output G scale b f ≤ ENNReal.ofReal C * ‖f.val‖ₑ

def C1 (scale C : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 1 → D.CapBound G scale C (fun z => (G.a z.2 z.1 : ℂ)^j)

def C2 (scale C : ℝ) : Prop :=
  ∀ b : Amplitude, Bounds.Bounded b → D.traceNorm G b < ⊤ → ∀ f : D.inputs,
    D.output G scale b f ≤ ENNReal.ofReal (C * A.Λ * A.scale) * D.traceNorm G b * ‖f.val‖ₑ

theorem output_one (b : Amplitude) (f : D.inputs) :
    D.output G 1 b f = eLpNorm (D.T G b f) 2 G.volumeG := by simp [output]

theorem finite_rays (f : D.inputs) :
    Measurable (rayMass (D.rep f)) ∧ MeasurableSet (exceptional (D.rep f)) ∧
      σ (exceptional (D.rep f)) = 0 :=
  ⟨rayMass_measurable (D.rep_measurable f),
    exceptional_null (D.rep_measurable f) (D.rep_integrable f)⟩

theorem product_integrable (hb : Bounds.Bounded b) (f : D.inputs) (x : Ambient) :
    Integrable (fun z : ℝ × Sphere => rayKernel G.u b (D.rep f) x z.2 z.1) (radial.prod σ) :=
  weighted_integrable G.smooth.continuous.measurable hb (D.rep_measurable f)
    (D.rep_integrable f) x

theorem angular_integrable (hb : Bounds.Bounded b) (f : D.inputs) (x : Ambient) :
    Integrable (ray G.u b (D.rep f) x) σ :=
  ray_integrable G.smooth.continuous.measurable hb (D.rep_measurable f) (D.rep_integrable f) x

theorem T_measurable (hb : Bounds.Bounded b) (f : D.inputs) : Measurable (D.T G b f) :=
  (ray_measurable G.smooth.continuous.measurable hb (D.rep_measurable f)).stronglyMeasurable
    |>.integral_prod_right' |>.measurable

theorem T_representative (b : Amplitude) (f : D.inputs) {g : Space → ℂ}
    (hg : Measurable g) (he : g =ᵐ[volume] f.val) (x : Ambient) :
    D.T G b f x = ∫ w, ray G.u b g x w ∂σ :=
  integral_congr_ae ((common_rays (E := ℂ) (D.rep_measurable f) hg
    ((D.rep_ae f).trans he.symm)).mono fun _ h => h _ _ _)

theorem T_normalized (hb : Bounds.Bounded b) (f : D.inputs) :
    Differentiate.normalization • D.T G b f =
      Bounds.operator G.smooth.continuous.measurable hb (D.includeInput f) :=
  polar_eq G.smooth.continuous.measurable hb (D.rep_measurable f) (D.includeInput f) (D.rep_ae f)

def extend (b : Amplitude) : Amplitude := (Prod.snd ⁻¹' D.cap).indicator b

theorem extend_bounded (hb : Bounds.Bounded b) : Bounds.Bounded (D.extend b) := by
  obtain ⟨C,hC,h⟩ := hb.bound
  refine ⟨hb.measurable.indicator ((A.cap_borel D.center).preimage measurable_snd),C,hC,?_⟩
  intro z
  by_cases hz : z ∈ Prod.snd ⁻¹' D.cap
  · rw [extend,indicator_of_mem hz]
    exact h _
  rw [extend,indicator_of_notMem hz,norm_zero]
  exact hC

theorem T_extend (b : Amplitude) (f : D.inputs) : D.T G (D.extend b) f = D.T G b f := by
  funext x
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  unfold ray
  split
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [rayKernel_eq _ _ _ _ _ hr,rayKernel_eq _ _ _ _ _ hr]
    by_cases hw : w ∈ D.cap
    · rw [extend,indicator_of_mem (show (x,w) ∈ Prod.snd ⁻¹' D.cap from hw)]
    have he := D.rep_off f (show r • w.val ∉ D.spectral from
      fun h => hw (((D.spectral_polar w hr).mp h).2))
    simp [he]
  · rfl

end Side
end Curvature.Initial.DiagonalCaps
