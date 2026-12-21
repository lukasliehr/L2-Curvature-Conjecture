import Curvature.WaveAtlas.Local.Block

/-!
# Uniform causal speed in the translated initial chart

For `st:fd203-3:local` use the lower spatial metric comparison
and the lapse upper bound from the product calculation.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas
open Harmonic (X)
open Einstein (point spacetime spacePart metric Sym)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

namespace Local
open Sobolev (axis)
open Einstein.NormalFlow (slab box)
open Einstein.CanonicalData (Field sliceIn)
open Einstein.Cap.Normal (pulled)

namespace Label
variable {Λ T J : ℝ} {Ω U : Set X} {h k : Field} {G : Einstein.X → Sym 4}
    {P : Patch Λ T J Ω h k G} (A : Label P U) {z : Einstein.X} {x : X} {p : ℝ × X}

set_option maxHeartbeats 800000 in
theorem comparison {t : ℝ} (ht : t ∈ Ioo (-T) T) (hx : x ∈ U) (v : X) :
    Real.exp (-(Forms.C₂ (2*Λ) J * |t|)) * A.spatialMetric (0,x) v v ≤
      A.spatialMetric (t,x) v v := by
  have hs : ∀ s ∈ uIcc 0 t, (s,x) ∈ box T U :=
    fun _ hu => ⟨ordConnected_Ioo.uIcc_subset P.flow_setting.zero ht hu,hx⟩
  exact (Compare.along (L := 2*Λ) (J := J) (t := t) (x := x)
    A.block hs (fun _ hu => ⟨A.coordinates (hs _ hu)⟩) v).1

theorem speed_bound
    (hl : ∀ x ∈ U, ∀ v, Λ⁻¹ * ‖v‖ ^ 2 ≤ A.spatialMetric (0,x) v v) :
    Transition.Speed (slab T U) A.g (speed Λ T J) := by
  intro z hz v hv
  let t := z 0
  let x := spacePart z
  let y := spacePart v
  let D := Forms.C₂ (2*Λ) J
  have hp : (t,x) ∈ box T U := hz
  have ha := zero_lt_one.trans_le P.lambda
  have hD : 0 < D := Forms.C₂_pos P.flow_setting.positive (zero_lt_one.trans_le P.bound)
  have hc : Real.exp (-(D*T)) ≤ Real.exp (-(D*|t|)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (abs_lt.mpr hp.1).le hD.le))
  have hm : Real.exp (-(D*T)) * (Λ⁻¹ * ‖y‖^2) ≤ Forms.h A.g z y y := by
    refine (mul_le_mul hc (hl x hp.2 y) (by positivity) (Real.exp_pos _).le).trans ?_
    have h := A.comparison (t := t) (x := x) hp.1 hp.2 y
    have hu : A.spatialMetric (t,x) = Forms.h A.g z := by
      unfold spatialMetric
      exact congrArg (Forms.h A.g) (show spacetime (t,x) = z from Einstein.point_spacePart z)
    rw [hu] at h
    exact h
  have hq : Forms.h A.g z y y ≤ (2*Λ)^2 * |v 0|^2 := by
    have H := (A.wave.lapse_bounds (A.chart_mem hz)).2
    rw [A.split hz] at hv
    refine le_trans (b := Einstein.NormalFlow.lapse G (A.chart z)^2 * |v 0|^2) ?_
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (A.wave.lapse_pos (A.chart_mem hz)).le H 2) (sq_nonneg _))
    rw [sq_abs]
    change Forms.h A.g z (spacePart v) (spacePart v) ≤ _
    linarith
  have hh := hm.trans hq
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),inv_mul_le_iff₀ ha] at hh
  apply le_of_sq_le_sq _ (mul_nonneg (speed_pos P.lambda T J).le (abs_nonneg _))
  rw [speed,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  exact hh.trans_eq (by unfold D; ring)

end Label
end Local
end Curvature.WaveAtlas
