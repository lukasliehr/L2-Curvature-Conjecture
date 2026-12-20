import Curvature.Extension.Classical.Residual.Remainder

/-!
# Enhanced estimate and first variation of the residual

The quadratic estimate holds both on the actual source Hilbert class
and for the mixed L¹ and weighted L² norm of the raw representative.
It identifies the partial derivatives on the correction slice without
differentiating a chosen representative.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Residual

open Hilbert.ImplicitBall

attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

theorem represents_N {z : Correction} (hz : z ∈ ball (0 : Correction) τ) :
    RepresentsY (N z) (NRaw z) := represents_F (correction_mem hz)

private theorem pair_control (u : Y) : ENNReal.ofReal ‖u‖ ≤ plus u.fst + plus u.snd := by
  have h : ‖u‖ ≤ ‖u.fst‖ + ‖u.snd‖ := by
    rw [WithLp.prod_norm_eq_of_L2]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg (norm_nonneg u.fst) (norm_nonneg u.snd)]⟩
  apply (ENNReal.ofReal_le_ofReal h).trans
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add (norm_le_plus _) (norm_le_plus _)

theorem raw_control {u : Y} {f : X → SourceValue} (hu : RepresentsY u f) :
    zPlusNorm f ≤ plus u.fst + plus u.snd := by
  let g (x : X) : SourceValue := WithLp.toLp 2 (u.fst.repr x, u.snd.repr x)
  have he : f =ᵐ[volume] g := by
    filter_upwards [hu.1, hu.2] with x hx hx'
    exact (WithLp.equiv 2 (ℝ × X)).injective (Prod.ext hx.symm hx'.symm)
  have hw : (fun x => p x ^ (3 / 2 : ℝ) • f x) =ᵐ[volume]
      (fun x => p x ^ (3 / 2 : ℝ) • g x) := he.mono fun _ h => congrArg (_ • ·) h
  rw [zPlusNorm, eLpNorm_congr_ae he, eLpNorm_congr_ae hw]
  exact plus_pair _ _

theorem N_quadratic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ ball (0 : Correction) τ,
      ‖N z‖ ≤ C * ‖z‖ ^ 2 ∧ zPlusNorm (NRaw z) ≤ ENNReal.ofReal (C * ‖z‖ ^ 2) := by
  obtain ⟨A, hA, ha⟩ := quadratic_first
  obtain ⟨B, hB, hb⟩ := quadratic_second
  refine ⟨A+B, add_nonneg hA hB, fun z hz => ?_⟩
  have hh : plus (N z).fst + plus (N z).snd ≤ ENNReal.ofReal ((A+B) * ‖z‖ ^ 2) := by
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    have h := add_le_add (ha _ (correction_mem hz) rfl) (hb _ (correction_mem hz) rfl)
    rw [correction_norm] at h
    exact h
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ((pair_control _).trans hh),
    (raw_control (represents_N hz)).trans hh⟩

private theorem quadratic_zero {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {f : V → U} {r C : ℝ}
    (hr : 0 < r) (hz : f 0 = 0)
    (h : ∀ z ∈ ball (0 : V) r, ‖f z‖ ≤ C * ‖z‖ ^ 2) :
    HasFDerivAt f (0 : V →L[ℝ] U) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : Continuous (fun z : V => C * ‖z‖) := continuous_const.mul continuous_norm
  have he : C * ‖(0 : V)‖ < ε := by simpa using hε
  filter_upwards [ball_mem_nhds (0 : V) hr, hc.continuousAt.eventually (gt_mem_nhds he)]
    with z hz' hε'
  simp only [zero_add, hz, sub_zero, zero_apply]
  apply (h z hz').trans
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (show C * ‖z‖ < ε from hε').le (norm_nonneg _)

theorem N_hasFDerivAt_zero : HasFDerivAt N (0 : Correction →L[ℝ] Y) 0 := by
  obtain ⟨C, _, hc⟩ := N_quadratic
  exact @quadratic_zero Correction Y _ correctionReal _ sourceReal N τ C
    τ_pos regular_N.zero fun z hz => (hc z hz).1

theorem N_deriv_zero : fderiv ℝ N 0 = 0 := N_hasFDerivAt_zero.fderiv

private theorem partial_derivative {V U D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : Domain V U → D} (h : Regular τ f) :
    HasFDerivAt (fun z : V => f (pair z (0 : U))) (Dx f (0 : V) (0 : U)) 0 := by
  have hd : DifferentiableAt ℝ f (pair (0 : V) (0 : U)) :=
    (h.smooth.contDiffAt (ball_mem_nhds _ τ_pos)).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp (f := fun z : V => pair z (0 : U)) 0 (horizontal_derivative (0 : V) (0 : U))

theorem Dx_F_zero : Dx F (0 : Correction) (0 : P) = 0 :=
  (partial_derivative regular_F).unique N_hasFDerivAt_zero

private theorem partial_zero_sub {V U D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : Domain V U → D} (h : Regular τ f) (L : V →L[ℝ] D)
    (hz : HasFDerivAt (fun z => L z - f (pair z 0)) (0 : V →L[ℝ] D) 0) :
    Dx f (0 : V) (0 : U) = L := by
  have ha := L.hasFDerivAt.sub (partial_derivative h)
  exact (sub_eq_zero.mp (ha.unique hz)).symm

theorem Dx_Phi_zero : Dx Phi (0 : Correction) (0 : P) = L0 :=
  @partial_zero_sub Correction P Y _ correctionReal _ pairReal _ sourceReal
    Phi regular_Phi L0 N_hasFDerivAt_zero

end Curvature.Extension.Classical.Residual
