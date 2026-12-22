import Curvature.Initial.SeedChart.Flat

/-!
# Sharp derivative bound for the spatial chart

The spatial operator norm and the mixed unit-pair supremum
occur in one sum in the global size. Use this same sum in
the perturbation inequality.
-/

open Filter Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SeedChart
open Angular (Sphere planeAt identifyPlane tangentIncl)
open Parabolic.Graph (Ambient)
open SelectedAngular (Seed globalSize mixed mixedSize)
open Bounds (Φ deviation)
open Optical (Dx angular)
open Inversion (flat flat_smooth_phase)

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


variable {u : Seed} {b : ℝ} (hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ u) (hb : 0 ≤ b)
    (h : globalSize u ≤ ENNReal.ofReal b)

include h

theorem components (w : Sphere) (x : Ambient) :
    ‖Dx u w x‖ₑ + mixedSize u w x ≤ ENNReal.ofReal b := by
  exact le_trans (le_iSup₂_of_le x w le_rfl) (le_add_self.trans h)

include hb

theorem spatial_le (w : Sphere) (x : Ambient) : ‖Dx u w x‖ ≤ b := by
  have he := le_trans le_self_add (components h w x)
  rwa [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff hb] at he

theorem mixed_le (w : Sphere) (x v : Ambient) (hv : ‖v‖ = 1) :
    ‖mixed u w x v‖ ≤ b - ‖Dx u w x‖ := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (sub_nonneg.mpr (spatial_le hb h w x)) ?_
  intro e he
  have ht : ‖Dx u w x‖ₑ + ‖mixed u w x v e‖ₑ ≤ ENNReal.ofReal b := by
    refine le_trans (add_le_add le_rfl ?_) (components h w x)
    exact le_iSup₂_of_le v hv (le_iSup₂_of_le e he le_rfl)
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff hb,add_comm] at ht
  exact le_sub_iff_add_le.mpr ht

include hs

theorem small_chart (w : Sphere) (x : Ambient) :
    ‖fderiv ℝ (Φ u w) x‖ ≤ b := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hb fun v hv => ?_
  rw [derivative_formula hs]
  refine (norm_add_le ..).trans ?_
  rw [sharp_norm,norm_smul,norm_eq_of_mem_sphere,mul_one]
  have ht := (Dx u w x).le_opNorm v
  rw [hv,mul_one] at ht
  exact (add_le_add ht (mixed_le hb h w x v hv)).trans_eq (by abel)

end Curvature.Initial.SeedChart
