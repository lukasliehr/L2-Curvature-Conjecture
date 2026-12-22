import Curvature.Initial.LeafAmplitude.Area
import Curvature.Initial.RadialPlancherel

/-!
# An amplitude on its own phase levels

In `st:fd085-1:leaf-amplitude`, both suprema are taken over points.
Neither one is an essential supremum in the direction variable.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Bounded)
open Inversion (Seed Sign p)
open Parabolic.Graph (Field)
open RadialPlancherel (profile)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (σ : Sign)
    {d : Space × Sphere → ℂ} {E : Set Sphere} {h : D} {R : ℝ}

namespace LeafAmplitude

theorem square {X Y : Type*} [MeasurableSpace X] [ENorm Y] (f : X → Y) (μ : Measure X) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero

end LeafAmplitude

namespace Phase

def densitySup := ⨆ x, ⨆ w, ENNReal.ofReal (rho g x * (a.signed σ).a w x)

def leafSup (d : Space × Sphere → ℂ) (E : Set Sphere) :=
  ⨆ w ∈ E, (a.signed σ).leafL2 w d

theorem density_le (x : Space) (w : Sphere) :
    ENNReal.ofReal (rho g x * (a.signed σ).a w x) ≤ a.densitySup σ :=
  le_iSup_of_le x (le_iSup_of_le w le_rfl)

theorem leaf_le (d : Space × Sphere → ℂ) {w : Sphere} (hw : w ∈ E) (s : ℝ) :
    eLpNorm (fun x => d (x.val,w)) 2 ((a.signed σ).area w s) ≤ a.leafSup σ d E :=
  le_iSup_of_le w (le_iSup_of_le hw (le_iSup_of_le s le_rfl))

theorem leaf_section (hd : Bounded d) {w : Sphere} (hw : w ∈ E)
    {F : ℝ → ℂ} (hF : Measurable F) :
    (∫⁻ x, ‖F (p u σ (x,w)) • d (x,w)‖ₑ ^ 2) ≤
      a.densitySup σ * (a.leafSup σ d E)^2 * ∫⁻ s, ‖F s‖ₑ ^ 2 := by
  let V (x : Space) := F (p u σ (x,w)) • d (x,w)
  have hv : Measurable V := (hF.comp ((a.signed σ).spatial w).continuous.measurable).smul
    (hd.measurable.comp (measurable_id.prodMk measurable_const))
  have hr : Measurable fun x => ENNReal.ofReal (rho g x) :=
    a.metric.smooth.continuous.matrix_det.sqrt.measurable.inv.ennreal_ofReal
  have he : (∫⁻ x, ‖V x‖ₑ ^ 2) =
      ∫⁻ x, ENNReal.ofReal (rho g x) * ‖V x‖ₑ ^ 2 ∂Continuity.dV g :=
    (congrArg (fun μ : Measure Space => ∫⁻ x, ‖V x‖ₑ ^ 2 ∂μ) a.volume_eq.symm).trans
      (lintegral_withDensity_eq_lintegral_mul _ hr (hv.enorm.pow_const (2:ℕ)))
  refine he.trans_le ?_
  rw [(a.signed σ).coarea w (f := fun x => ENNReal.ofReal (rho g x) * ‖V x‖ₑ ^ 2) (hr.mul (hv.enorm.pow_const (2:ℕ))),
    ← lintegral_const_mul _ (hF.enorm.pow_const (2:ℕ))]
  refine lintegral_mono fun s => ?_
  let μ := (a.signed σ).area w s
  calc
    _ ≤ ∫⁻ x, (a.densitySup σ * ‖F s‖ₑ^2) * ‖d (x.val,w)‖ₑ^2 ∂μ := by
      refine lintegral_mono fun x => ?_
      have hx : p u σ (x.val,w) = s := x.property.2
      have hp : 0 ≤ rho g x.val := inv_nonneg.mpr (Real.sqrt_nonneg _)
      simp only [V,hx,enorm_smul,mul_pow]
      calc
        _ = (ENNReal.ofReal (rho g x.val * (a.signed σ).a w x.val) * ‖F s‖ₑ^2) *
            ‖d (x.val,w)‖ₑ^2 := by rw [ENNReal.ofReal_mul hp]; ac_rfl
        _ ≤ _ := mul_le_mul_left (mul_le_mul_left (a.density_le σ _ _) _) _
    _ ≤ _ := by
      have hm : Measurable fun x : ((a.signed σ).phase w).level s => d (x.val,w) :=
        hd.measurable.comp (measurable_subtype_coe.prodMk measurable_const)
      rw [lintegral_const_mul _ (hm.enorm.pow_const (2:ℕ)),← LeafAmplitude.square]
      exact (mul_le_mul_right (pow_le_pow_left₀ (by simp) (a.leaf_le σ d hw s) 2)
        (a.densitySup σ * ‖F s‖ₑ^2)).trans_eq (mul_right_comm _ _ _)

end Phase
end Curvature.Initial.ScalarAssembly
