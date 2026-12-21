import Curvature.Einstein.EndWaves.Transfer.Window
import Curvature.Connection.Buffer.Derivatives
import Curvature.Connection.Buffer.Multiplier

/-!
# Multiplication at exactly one spatial derivative

The map U ↦ p∂ᵢU is continuous linear from H² into H¹. Its action
on the H² time derivative is identified by the classical slice
representative, without any bound on second derivatives of p.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator BoundedContinuousFunction
noncomputable section

namespace Curvature.Einstein.EndWaves.Transfer

open Sobolev (axis Hs classicalGradient)
open Iteration (Domain Order size)
open Iteration.Energy (H₁ L₂)
open Reduction (State E)
open Connection.Buffer (Cb H)

variable {p : Domain → ℝ} {Λ L T t : ℝ} {g : X → Sym 4}

theorem Cutoff.exists_bounded (hp : Cutoff p) : ∃ v : Cb 1 ℝ, Cb.field v = p := by
  refine (Cb.exists_iff 1 p).mpr ⟨hp.smooth.of_le (by simp),?_⟩
  rintro ⟨α,ha⟩
  have hh := Weighted.mem_indices.mp ha
  change ∃ C : ℝ, ∀ x, ‖Mixed.derivs axis α p x‖ ≤ C
  induction α using Mixed.index_induction with
  | base => rw [Mixed.derivs_zero]; exact hp.bounded
  | step α i _ =>
    rw [Weighted.degree_step] at hh
    rw [Weighted.degree_eq_zero.mp (by omega : Weighted.degree α = 0),zero_add,
      Mixed.derivs_axis,Weighted.coordinateDirections_unit]
    obtain ⟨C,hC⟩ := hp.boundD
    refine ⟨C,fun x => ?_⟩
    exact ((fderiv ℝ p x).le_of_opNorm_le (hC x) (axis i)).trans_eq (by simp)

private theorem step_order (i : Fin 3) : Weighted.degree (Mixed.unitIndex i) + 1 ≤ 2 := by simp

def lift (hp : Cutoff p) (i : Fin 3) : Order State 2 →L[ℝ] H₁ :=
  (Wave.lower (by norm_num : (1:ℝ) ≤ ↑(1:ℕ))).comp
    ((H.fourier 1).comp
      ((H.multiply 1 (ContinuousLinearMap.lsmul ℝ ℝ) hp.exists_bounded.choose).comp
        ((H.derivative (step_order i)).comp (H.ofFourier 2))))

set_option maxHeartbeats 550000 in
theorem lift_ae (hp : Cutoff p) (i : Fin 3) {u : Order State 2} {f : Domain → State}
    (hs : ContDiff ℝ ∞ f) (he : (Wave.physical 2 u : Domain → State) =ᵐ[volume] f) :
    (Wave.value (lift hp i u) : Domain → State) =ᵐ[volume]
      (fun x => p x • fderiv ℝ f x (axis i)) := by
  let v := H.derivative (step_order i) (H.ofFourier 2 u)
  have he' : (H.value 2 (H.ofFourier 2 u) : Domain → State) =ᵐ[volume] f := by
    rw [← H.physical]
    change (Wave.physical 2 (Connection.Buffer.recover 2
      (Connection.Buffer.encode 2 u)) : Domain → State) =ᵐ[volume] _
    rw [Connection.Buffer.recover_encode]
    exact he
  have hd := H.derivative_weak (step_order i) (H.ofFourier 2 u)
  rw [Sobolev.HasWeakPartial,Weighted.coordinateDirections_unit] at hd
  have hv : (H.value 1 v : Domain → State) =ᵐ[volume] fun x => fderiv ℝ f x (axis i) := by
    have hc : ContDiffOn ℝ 1 f (⊤ : Weighted.Region) := (hs.of_le (by simp)).contDiffOn
    simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using!
      (hd.congr (ae_restrict_of_ae he') EventuallyEq.rfl).unique
        (Sobolev.hasWeakDeriv_of_contDiffOn hc (axis i))
  rw [lift,Wave.value,ContinuousLinearMap.comp_apply,Wave.physical_lower,
    ContinuousLinearMap.comp_apply,H.physical]
  refine (H.multiply_ae _ _ v).trans ?_
  filter_upwards [hv] with x hx
  rw [hp.exists_bounded.choose_spec,hx]
  rfl

def weightedVelocity (p : Domain → ℝ) (g : X → Sym 4) (i : Fin 3) : Iteration.Field State :=
  fun t x => p x • fderiv ℝ (velocity g t) x (axis i)

namespace Window

variable (h : Window Λ L T g) (hp : Cutoff p) (i : Fin 3)
local notation "I" => Icc (-T) T

def u (t : ℝ) := Transfer.lift hp i (h.lift t)

def v (t : ℝ) := Wave.value (Transfer.lift hp i (derivWithin h.lift I t))

theorem u_cont : ContinuousOn (h.u hp i) I :=
  (Transfer.lift hp i).continuous.comp_continuousOn h.regular.continuousOn

theorem v_cont : ContinuousOn (h.v hp i) I :=
  Wave.value.continuous.comp_continuousOn ((Transfer.lift hp i).continuous.comp_continuousOn
    (h.regular.continuousOn_derivWithin h.unique le_rfl))

theorem u_ae (ht : t ∈ I) :
    (Wave.value (h.u hp i t) : Domain → State) =ᵐ[volume] W p g i t :=
  lift_ae hp i (h.state_smooth ht) (h.represents _ ht)

theorem v_ae (ht : t ∈ I) :
    (h.v hp i t : Domain → State) =ᵐ[volume] weightedVelocity p g i t :=
  lift_ae hp i (h.velocity_smooth ht) (h.velocity_ae ht)

theorem u_deriv (ht : t ∈ I) :
    HasDerivWithinAt (fun s => Wave.value (h.u hp i s)) (h.v hp i t) I t :=
  (Wave.value.comp (Transfer.lift hp i)).hasFDerivAt.comp_hasDerivWithinAt _
    (h.regular.differentiableOn one_ne_zero t ht).hasDerivWithinAt

theorem weak_ae (j : Fin 3) (ht : t ∈ I) :
    (Wave.weakD j (h.u hp i t) : Domain → State) =ᵐ[volume] Iteration.spatial (W p g i) j t := by
  have hw := (Wave.weakD_spec j _).congr (ae_restrict_of_ae (h.u_ae hp i ht)) EventuallyEq.rfl
  have hc : ContDiffOn ℝ 1 (W p g i t) (⊤ : Weighted.Region) :=
    (hp.smooth.smul (((h.state_smooth ht).fderiv_right
      (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply (contDiff_const (c := axis i)))).of_le
      (by simp) |>.contDiffOn
  simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using!
    hw.unique (Sobolev.hasWeakDeriv_of_contDiffOn hc (axis j))

end Window
end Curvature.Einstein.EndWaves.Transfer
