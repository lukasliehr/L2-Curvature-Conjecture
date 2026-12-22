import Curvature.Exterior.Column.Physical.Basic

/-!
# Cauchy levels of the physical column

For `st:fd094-1:comparison`, bound the Euclidean speed only at
points of the actual cut. The ambient extension may have different
bounds outside the closed cylinder. Apply the closed product
criterion using the complete Euclidean labels.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology RealInnerProductSpace Real
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector Sym spacePart)
open Einstein.BottomConstraints (Data NormalExtension ambient domain)
open Einstein.CanonicalData (spatialOut)
open TimeCut (restricted)

local notation "D₄" => 𝓘(ℝ,X)
local notation "S₃" => 𝓘(ℝ,SpatialVector)
local notation "R" => (𝓡∂ 4)

attribute [local instance] charts leafManifold

variable {S Λ : ℝ} {n : X → ℝ} {g : X → Sym 3} (A : NormalExtension S univ n g)
    (ha : A.V = univ) (d : Data S univ n g) (hΛ : 1 ≤ Λ)
    (hl : ∀ z ∈ domain S univ, n z ≤ 1)
    (hlow : ∀ z ∈ domain S univ, ∀ v : SpatialVector, Λ⁻¹ * ‖v‖^2 ≤
      RicciCoordinates.form (g z).val v v)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

include ha d hΛ hl hlow

private theorem speed_estimate {z : X} (hz : z ∈ domain S univ) (v : X)
    (hv : ambient A.N A.G z v v ≤ 0) (ht : 0 < v 0) :
    ‖spacePart v‖ ≤ √Λ * v 0 := by
  have hp := zero_lt_one.trans_le hΛ
  have hn := d.positive z hz
  rw [A.agree ⟨hz,ha.ge (mem_univ _)⟩,Einstein.BottomConstraints.ambient_apply] at hv
  have hm : Λ⁻¹ * ‖spacePart v‖^2 ≤ (v 0)^2 := by
    refine (hlow z hz _).trans (le_trans (b := (n z)^2 * (v 0)^2) ?_ ?_)
    · linarith only [hv]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hn.le (hl z hz))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hp.le]
  exact (inv_mul_le_iff₀ hp).mp hm

variable (H : Temporal.Space D₄ (ambientMetric A) times clock)
    (C : TimeCut.Structure D₄ clock (interval d))

include H

theorem column_speed :
    letI := C.charts
    Causal.SpeedBound R (C.metric (ambientMetric A)) (restricted clock (interval d))
      (euclideanField SpatialVector) (spacePart ∘ Subtype.val) (√Λ) := by
  letI := C.charts
  letI := C.manifold
  intro x v hv
  let w : X := mfderiv R D₄ Subtype.val x v
  have hf := C.map_future H.slab.metric H.slab.clock x v hv
  have ht := hf.clock_pos H.slab.metric.toSmoothMetric (H.slab.timelike x.val)
  rw [clock_derivative] at ht
  have he := C.smooth.mdifferentiable (by simp) x
  have hs : mfderiv R S₃ (spacePart ∘ Subtype.val) x v = spacePart w := by
    have hd := mfderiv_comp_apply x (spatialOut.contDiff.contMDiff.mdifferentiable
      (by simp : (∞:ℕ∞ω) ≠ 0) x.val) he v
    rw [mfderiv_eq_fderiv,spatialOut.fderiv] at hd
    exact hd
  have hc : mvfderiv R (restricted clock (interval d)) x v = w 0 :=
    (mfderiv_comp_apply x (H.slab.clock.mdifferentiable one_ne_zero x.val) he v).trans
      (clock_derivative x.val w)
  dsimp only
  rw [hs,hc]
  change √⟪spacePart w,spacePart w⟫ ≤ _
  rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  exact speed_estimate A ha d hΛ hl hlow (carrier_mem d x) w hf.causal ht

theorem column_cauchy :
    letI := C.charts
    ∀ s ∈ (interval d).carrier,
      Causal.Cauchy R (C.metric (ambientMetric A))
        (normal R (C.metric (ambientMetric A)) (restricted clock (interval d)))
        ((R).boundary (Carrier d)) (restricted clock (interval d)) s := by
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := clock) (K := interval d) (J := times) (within d)
  have hs : ContMDiff D₄ S₃ 1 spacePart := spatialOut.contDiff.contMDiff
  intro s h
  exact Causal.closed_levels (C.temporalSpace H (within d)) (c := S) rfl
    label_metric label_complete (product d) (product_level d) (hs.comp (C.smooth.of_le (by simp)))
    (column_speed A ha d hΛ hl hlow H C) ⟨s,h⟩

end Curvature.Exterior.Column
