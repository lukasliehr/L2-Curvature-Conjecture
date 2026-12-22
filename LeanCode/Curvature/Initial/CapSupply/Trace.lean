import Curvature.Initial.PacketInput
import Curvature.Initial.LeafAmplitude
import Curvature.Initial.PacketSobolev.Volume

/-!
# Trace estimate on one angular cap

Lemma 62.11, `st:initial-dd:near-supply:cap` (1). The coefficient
comes from the area of the chordal cap, the bound on the signed
lapse times the reciprocal density, and conversion of Lebesgue
volume back to metric volume.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapSupply
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport band cap width extended)
open Bounds (D Bounded)
open Inversion (Seed Amplitude)
open Differentiate (unit normalization)
open Optical.NormalData (plus)
open PacketInput (Parameters Input)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


def coCost (B c : ℝ) := max 1 (4 * √(2 * π * (π * c^2) * normalization^2 * 6 * B^2))

theorem coCost_one (B c : ℝ) : 1 ≤ coCost B c := le_max_left ..

variable {P : Parameters} {ε B c Λ : ℝ} (I : Input P ε)
    (hB : 2 ≤ B) (hc : 1 ≤ c) (hΛ : 1 ≤ Λ) (hh : c * (width hΛ).val ≤ 1/4)
    {ν : Sphere} {f : D} (hf : f ∈ band Λ B)
    (hs : AngleSupport f (cap ν (c * (width hΛ).val)))


theorem density_le : I.phase.densitySup plus ≤ ENNReal.ofReal 6 := by
  apply iSup_le
  intro x
  apply iSup_le
  intro w
  have hm : 1/4 ≤ √(I.g x).det := (PacketSobolev.density I.geometry x).1
  have hr : ScalarAssembly.rho I.g x ≤ 4 := by
    rw [ScalarAssembly.rho,inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have ha := I.signed_lapse plus w x
  change ENNReal.ofReal (ScalarAssembly.rho I.g x * I.prepared.a plus w x) ≤ _
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul hr ha.2 (by linarith [ha.1]) (by norm_num)).trans
    (by norm_num))

theorem leaf_eq (d : Amplitude) (E : Set Sphere) :
    I.phase.leafSup plus d E = ⨆ w ∈ E, ⨆ s,
      eLpNorm (fun x => d (x.val,w)) 2 (I.geometry.area w s) := by
  let F (u : Seed) (a : Bounds.Regular I.g u) := ⨆ w ∈ E, a.leafL2 w d
  have he (u : Seed) (a : Bounds.Regular I.g u) (hu : u = I.u) :
      F u a = F I.u I.graph.toRegular := by subst u; rfl
  change F _ (I.phase.signed plus) = _
  rw [he _ _ (Optical.NormalData.signed_plus I.u)]
  simp_rw [I.same_area]
  rfl

include hf in
theorem radial : BallSupport f (B * Λ) := by
  filter_upwards [hf] with ξ h hr
  exact h (fun he => hr.not_ge he.2)

include hc hh hf hs in
theorem trace_bound {d : Amplitude} (hd : Bounded d)
    (hG : I.phase.leafSup plus d (cap ν (c * (width hΛ).val)) < ⊤) :
    eLpNorm (I.phase.T plus hd f) 2 I.geometry.volumeG ≤
      ENNReal.ofReal (coCost B c * Λ * (width hΛ).val) *
      I.phase.leafSup plus d (cap ν (c * (width hΛ).val)) * ‖f.val‖ₑ := by
  let h := (width hΛ).val
  let E := cap ν (c * h)
  let G := I.phase.leafSup plus d E
  let K := √(2 * π * (π * c^2) * normalization^2 * 6 * B^2)
  have hc' : 0 < c := by linarith
  have hΛ' := zero_lt_one.trans_le hΛ
  have hp : 0 < h := (width hΛ).property.1
  have he : Angular.σ.real E = π * (c*h)^2 := by
    rw [Measure.real,ScalarAssembly.cap_area ν (by positivity),min_eq_left (hh.trans
      (by norm_num : (1:ℝ)/4 ≤ 2)),ENNReal.toReal_ofReal (by positivity)]
  have hρ := (density_le I).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hm,h₁,h₂⟩ := I.phase.leaf_amplitude plus hd measurableSet_closedBall hs
    (radial hf) hρ hG
  have hu : (I.phase.densitySup plus).toReal ≤ 6 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (density_le I)
  have hl : lpNorm (I.phase.T plus hd f) 2 volume ≤ K * Λ * h * G.toReal * ‖f.val‖ := by
    apply le_of_sq_le_sq _ (by unfold K; positivity)
    refine (h₁.trans h₂).trans ?_
    rw [he]
    calc
      _ ≤ 2 * π * (π * (c*h)^2) * normalization^2 * 6 * G.toReal^2 * (B*Λ)^2 * ‖f.val‖^2 := by
        gcongr
      _ = _ := by
        unfold K
        conv_rhs => rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
        ring
  have he' : extended (I.phase.T plus hd f) ≤ ENNReal.ofReal (K*Λ*h) * G * ‖f.val‖ₑ := by
    have hu' := ENNReal.ofReal_le_ofReal hl
    rw [← toReal_eLpNorm hm.1,ENNReal.ofReal_toReal hm.2.ne,ENNReal.ofReal_mul
      (show 0 ≤ K*Λ*h*G.toReal by unfold K; positivity),
      ENNReal.ofReal_mul (show 0 ≤ K*Λ*h by unfold K; positivity),
      ENNReal.ofReal_toReal (show G ≠ ⊤ from hG.ne),ofReal_norm] at hu'
    exact hu'
  refine (PacketSobolev.to_metric I.geometry (by norm_num : (1:ℝ≥0∞) ≤ 2) _).trans
    ((mul_le_mul_right he' 4).trans ?_)
  rw [← mul_assoc,← mul_assoc,show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num),← mul_assoc,← mul_assoc]
  exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 4*K ≤ coCost B c from le_max_right ..) hΛ'.le) hp.le)) _) _

end Curvature.Initial.CapSupply
