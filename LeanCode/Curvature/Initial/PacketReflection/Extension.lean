import Curvature.Initial.PacketReflection.Closure

/-!
# Extension from the bounded frequency domain

The same bounded operator serves all derivative estimates. The
restriction to a closed ball keeps its upper radius exactly.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Initial.PacketReflection
open Angular (Sphere Space)
open PacketInput (Parameters Input)
open Bounds (D Bounded)
open GlobalGram (Operator Agrees)
open FIO (Scalar)
open ScalarAssembly (extended BallSupport)
open ScalarSigns (timesRadius timesRadius_ae)
open Inversion (Sign Amplitude)
open WordDerivatives (Bound)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε A : ℝ} {d : Input P ε} {σ : Sign}
    {b : Amplitude} {hb : Bounded b}

theorem radius_bound (f : D) (R : ℝ) (hR : 0 < R) (hf : BallSupport f R) :
    ‖(timesRadius f).val‖ ≤ R * ‖f.val‖ := by
  have hh : eLpNorm (timesRadius f).val 2 volume ≤ ENNReal.ofReal R * eLpNorm f.val 2 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
    filter_upwards [timesRadius_ae f,hf] with ξ he hn
    rw [he,Bounds.radial,norm_smul,norm_norm]
    rcases le_or_gt ‖ξ‖ R with h|h
    · exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    rw [hn h,norm_zero,mul_zero,mul_zero]
  rw [← Lp.enorm_def,← Lp.enorm_def,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_mul hR.le] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

def Core (d : Input P ε) (σ : Sign) {b : Amplitude} (hb : Bounded b) (A : ℝ) :=
  ∀ f : D, extended (d.phase.T σ hb f) ≤ ENNReal.ofReal A * ‖f.val‖ₑ ∧
    Bound (d.phase.T σ hb f) (A * ‖(timesRadius f).val‖)

variable (h : Core d σ hb A)

def realize (h : Core d σ hb A) : D →ₗ[ℂ] Scalar where
  toFun f := (h f).2.mem.toLp _
  map_add' f g := by
    refine Lp.ext ((h (f+g)).2.mem.coeFn_toLp.trans
      (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm))
    rw [map_add]
    exact ((h f).2.mem.coeFn_toLp.add (h g).2.mem.coeFn_toLp).symm
  map_smul' c f := by
    refine Lp.ext ((h (c • f)).2.mem.coeFn_toLp.trans
      (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm))
    rw [map_smul]
    exact ((h f).2.mem.coeFn_toLp.const_smul c).symm

include h

theorem extend (ha : 0 ≤ A) : ∃ T : Operator, Extension d σ hb A T := by
  have hn (f : D) : ‖realize h f‖ ≤ A * ‖f‖ := by
    have hh := (h f).1
    rw [ScalarAssembly.extended_eq (h f).2.mem] at hh
    change ‖realize h f‖ₑ ≤ ENNReal.ofReal A * ‖f.val‖ₑ at hh
    rw [← ofReal_norm,← ofReal_norm,
      ← ENNReal.ofReal_mul ha] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  let L : D →L[ℂ] Scalar := (realize h).mkContinuous A hn
  obtain ⟨T,ht,hT,hu⟩ := Sobolev.extension_of_dense_submodule D GlobalGram.dense L
  have he : Agrees d.phase σ hb T := fun f => by rw [ht]; exact (h f).2.mem.coeFn_toLp
  have hd (f g : Scalar) (hr : FIO.Coercivity.Radial f g) : Bound (T f) (A * ‖g‖) :=
    closure T ha (fun v => to_energy (h v).2 (he v)) hr
  refine ⟨T,he,fun S hS => hu S fun v => Lp.ext ((hS v).trans (ht v ▸ he v).symm),
    hT.trans_le ((realize h).mkContinuous_norm_le ha hn),hd,?_⟩
  intro f R hR hf
  have hv := hd f.val (timesRadius f).val (timesRadius_ae f)
  obtain ⟨G,hG,hg⟩ := hv.gradient
  exact ⟨hv.mem,hv.one,G,hG,hg.trans ((mul_le_mul_of_nonneg_left
    (radius_bound f R hR hf) ha).trans_eq (mul_assoc ..).symm)⟩

end Curvature.Initial.PacketReflection
