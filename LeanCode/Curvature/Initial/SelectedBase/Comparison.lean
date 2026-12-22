import Curvature.Initial.SelectedBase.Round

/-!
# Scalar assembly hypotheses from the uniform physical seed

The radius is 3/2 for the phase comparison. The scalar assembly
uses 3C for the order-two comparison and C for chart distortion.
Both estimates follow at the same size as the seed.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedBase
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field)
open Inversion (Seed Sign p q)
open Bounds (GraphData Φ deviation)
open PacketInput (Parameters Base)
open SelectedAngular (roundSize globalSize secondSize)
open ScalarAssembly (A1 A2 A3 Comparison kappa roundC2)

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


variable (P : Parameters) {G g : Field} {u : Seed} {D ε : ℝ} (h : PhysicalSeed.Result G g u (D*ε))
    (he : ε ∈ Ioc (0:ℝ) P.ε₀) (hD : D ≤ P.C)


section Seed
variable {b : ℝ} (H : PhysicalSeed.Result G g u b)
include H

theorem affine : A1 u (3/2) := fun x hx w => sub_eq_zero.mpr (H.data.exterior x hx w)

theorem slope (x : Space) (w : Sphere) :
    ‖Optical.Dx (deviation u) w x‖ₑ ≤ ENNReal.ofReal b := by
  refine le_trans ?_ H.close
  refine le_trans ?_ le_add_self
  exact le_iSup₂_of_le x w le_self_add

theorem chart_small : kappa u ≤ ENNReal.ofReal b := by
  refine iSup₂_le fun x w => ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((H.chart w).derivative x)

theorem chart (w : Sphere) :
    ∃ d : Space ≃ₘ^1⟮𝓘(ℝ,Space),𝓘(ℝ,Space)⟯ Space, ⇑d = Φ u w := by
  let d := (H.chart w).diffeomorph
  exact ⟨⟨d.toEquiv,d.contMDiff_toFun.of_le (by simp),d.contMDiff_invFun.of_le (by simp)⟩,rfl⟩

theorem determinant (w : Sphere) (x : Space) :
    1/8 ≤ |(fderiv ℝ (Φ u w) x).det| := by
  refine le_trans (b := ((1:ℝ)-1/8)^3) (by norm_num)
    ((pow_le_pow_left₀ (by norm_num) (sub_le_sub_left H.small.2 1) 3).trans ?_)
  exact (H.chart w).det x

theorem sign (σ : Sign) (w : Sphere) (x : Space) :
    1/2 ≤ Optical.Dx (p u σ) w x w.val := by
  have hh : ‖Optical.Dx (p u σ) w x - innerSL ℝ w.val‖ ≤ b :=
    SignedChart.slope_error H.data.smooth σ w (H.chart _) x
  have ht := (Optical.Dx (p u σ) w x - innerSL ℝ w.val).le_of_opNorm_le hh w.val
  rw [sub_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,
    one_pow,mul_one,Real.norm_eq_abs] at ht
  linarith only [(abs_le.mp ht).1,H.small.2]

theorem sign_inner (σ : Sign) (w : Sphere) (x : Space) :
    1/2 ≤ ⟪w.val,q u σ (x,w)⟫ := by
  rw [real_inner_comm,q,Optical.NormalData.column_apply]
  exact sign H σ w x

end Seed

include h he hD

theorem close : A2 P.scalar.Cq ε u := by
  have h₀ : (⨆ x, roundC2 (fun w => deviation u (x,w))) ≤ 2 * ENNReal.ofReal (D*ε) :=
    iSup_le fun x => (round (SeedChart.deviation_smooth h.data.smooth) x).trans
      (mul_le_mul_right ((le_iSup (roundSize (deviation u)) x).trans h.round) _)
  have h₁ : (⨆ x, ⨆ w, ‖Optical.Dx (deviation u) w x‖ₑ) ≤ ENNReal.ofReal (D*ε) :=
    iSup₂_le (slope h)
  refine (add_le_add h₀ h₁).trans ?_
  change _ ≤ ENNReal.ofReal (3 * P.C * ε)
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),ENNReal.ofReal_ofNat]
  have ht := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hD he.1.le)
  exact (add_le_add (mul_le_mul_right ht 2) ht).trans_eq (by ring)

theorem charts : A3 P.scalar.Cκ ε u :=
  ⟨chart h,(chart_small h).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hD he.1.le)),
    ((mul_le_mul_of_nonneg_left he.2 P.pos.le).trans P.small).trans (by norm_num)⟩

theorem comparison : Comparison P.scalar ε (3/2) u :=
  ⟨he,affine h,close P h he hD,charts P h he hD⟩

end Curvature.Initial.SelectedBase
