import Curvature.Initial.SignedChart.Linear

/-!
# Sharp Euclidean bounds for the signed charts

A fixed linear isometry identifies both signed differentials
with Cartesian ones. Its first component gives the spatial
covector, with the original direction as its Euclidean reference.
-/

open Filter Metric Set Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SignedChart
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form)
open Optical (Dx PhaseSpace phaseMap)
open Optical.NormalData (Sign signed plus minus DifferentialBound ChartBounds)
open SelectedAngular (Seed globalSize)
open Bounds (Φ deviation)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "M" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))
variable {u : Seed} {g : Field} {b : ℝ} (hs : ContMDiff M 𝓘(ℝ,ℝ) ∞ u)

open SeedChart (Result)

include hs in
theorem slope_error (σ : Sign) (w : Sphere) (h : Result u (argument σ w) b) (x : Ambient) :
    ‖Dx (signed u σ) w x - innerSL ℝ w.val‖ ≤ b := by
  let L := innerSL ℝ w.val
  have he : (fun y => signed u σ (y,w)) = L ∘ Φ u (argument σ w) :=
    funext fun _ => scalar hs σ w _
  have hd := (h.smooth.differentiable (by simp) x).hasFDerivAt
  have hl : ‖L‖ = 1 := by rw [show L = innerSL ℝ w.val from rfl,innerSL_apply_norm,
    norm_eq_of_mem_sphere]
  have hu := L.opNorm_comp_le (fderiv ℝ (Φ u (argument σ w)) x - ContinuousLinearMap.id ℝ Ambient)
  rw [Dx,he,(L.hasFDerivAt.comp x hd).fderiv]
  rw [ContinuousLinearMap.comp_sub,ContinuousLinearMap.comp_id,hl,one_mul] at hu
  exact hu.trans (h.derivative x)

include hs in
theorem slope (hb : b ∈ Icc (0:ℝ) (1/8)) (σ : Sign) (w : Sphere)
    (h : Result u (argument σ w) b) (x : Ambient) :
    ‖Dx (signed u σ) w x‖ ∈ Icc (3/4:ℝ) (5/4) := by
  have he := (abs_norm_sub_norm_le (Dx (signed u σ) w x) (innerSL ℝ w.val)).trans
    (slope_error hs σ w h x)
  rw [innerSL_apply_norm,norm_eq_of_mem_sphere] at he
  exact ⟨by linarith only [(abs_le.mp he).1,hb.2],by linarith only [(abs_le.mp he).2,hb.2]⟩

private theorem transport {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : Ambient ≃ₘ[ℝ] V) (f : Ambient → Ambient) (hf : ContDiff ℝ ∞ f)
    (he : ∀ a b, ‖e a - e b‖ = ‖f a - f b‖) (x v : Ambient) :
    ‖fderiv ℝ e x v‖ = ‖fderiv ℝ f x v‖ := by
  have ht := ((e.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm
  have hu := ((hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm
  exact tendsto_nhds_unique_of_eventuallyEq ht hu (.of_forall fun t => by
    dsimp only
    rw [norm_smul,norm_smul,he])

theorem differential (σ : Sign) (w : Sphere) (h : Result u (argument σ w) b) (x v : Ambient) :
    ‖fderiv ℝ (diffeo σ w h) x v‖ = ‖fderiv ℝ (Φ u (argument σ w)) x v‖ := by
  refine transport (diffeo σ w h) _ h.smooth (fun a b => ?_) x v
  let L := (iso w).symm.toLinearEquiv.toLinearMap
  change ‖L (Φ u (argument σ w) a) - L (Φ u (argument σ w) b)‖ = _
  rw [← map_sub]
  exact (iso w).symm.norm_map _

variable (hb : b ∈ Icc (0:ℝ) (1/8)) (σ : Sign) (w : Sphere)
    (h : Result u (argument σ w) b)

include hb

theorem forward : DifferentialBound (diffeo σ w h) (9/8) := by
  intro x
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  rw [differential]
  exact (h.differential x v).2.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hb.2]) (norm_nonneg _))

theorem reverse : DifferentialBound (diffeo σ w h).symm (8/7) := by
  intro y
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  let e := diffeo σ w h
  have hl := (h.differential (e.symm y) (fderiv ℝ e.symm y v)).1
  rw [← differential σ w h] at hl
  have hi := Optical.NormalData.inverse_differential e.symm y v
  have hh : (7/8:ℝ) * ‖fderiv ℝ e.symm y v‖ ≤ ‖v‖ :=
    (mul_le_mul_of_nonneg_right (by linarith only [hb.2] : (7/8:ℝ) ≤ 1-b)
      (norm_nonneg _)).trans (hl.trans_eq (congrArg norm hi))
  change ‖fderiv ℝ e.symm y v‖ ≤ _
  linarith only [hh]

end Curvature.Initial.SignedChart
