import Curvature.Registration.Family.Geometry.Region
import Mathlib.Analysis.Calculus.FDeriv.Norm

/-!
# Strict dual cone and coordinate speed

On the side of a registered comparison use the clock component of
the causal speed estimate. For strict duality, a hypothetical
nontimelike gradient can be shifted by a nonnegative multiple of
the observer to give a future causal vector annihilated by the
covector, contradicting strict outflow.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
open Extension.Classical (Choices Setup ReferenceData)
open ScalarRegion (column)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

open ScalarRegion (causal)

namespace FamilyGeometry

theorem strict_dual {g : Chart.Form Model} {T Y : Model}
    (hs : ∀ u v, g u v = g v u) (ht : g T T = -1)
    (h : ∀ V, causal g T V → g Y V < 0) : g Y Y < 0 ∧ g Y T < 0 := by
  have hn : g T T < 0 := ht.trans_lt neg_one_lt_zero
  have hd := h T ⟨fun he => by simp [he] at hn,hn.le,hn⟩
  refine ⟨?_,hd⟩
  by_contra! hY
  let k := -(g Y Y) / g Y T
  have hk : 0 ≤ k := div_nonneg_of_nonpos (neg_nonpos.mpr hY) hd.le
  let V := Y + k • T
  have hv : g Y V = 0 := by
    unfold V
    rw [map_add,map_smul,smul_eq_mul]
    exact (congrArg (g Y Y + ·) (div_mul_cancel₀ _ hd.ne)).trans (add_neg_cancel _)
  have he : g V T < 0 := by
    unfold V
    rw [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,ht,mul_neg_one]
    exact add_neg_of_neg_of_nonpos hd (neg_nonpos.mpr hk)
  have hc : g V V ≤ 0 := by
    change g (Y + k • T) V ≤ 0
    rw [map_add g,add_apply,map_smul g,smul_apply,smul_eq_mul,hv,zero_add,hs T V]
    exact mul_nonpos_of_nonneg_of_nonpos hk he.le
  exact (h V ⟨fun he' => by simp [he'] at he,hc,he⟩).ne hv

end FamilyGeometry

namespace UnitSlab
variable (R : UnitSlab true) {z : Model} {v : Model}

theorem coordMetric_invertible (hz : z ∈ SpatialCap.slab) : (R.coordMetric z).IsInvertible := by
  apply Chart.Form.invertible_of_injective
  intro u v he
  apply (R.coord_invertible hz).injective
  apply R.slab.metric.nondegenerate
  ext w
  obtain ⟨a,rfl⟩ := (R.coord_invertible hz).surjective w
  exact DFunLike.congr_fun he a

theorem coord_causal (hz : z ∈ SpatialCap.slab)
    (hv : causal (R.coordMetric z) (R.coordT z) v) :
    Causal.Future A R.g R.T (R.Y z) (R.frame z.1 z.2 v) := by
  refine ⟨(map_ne_zero_iff _ (R.coord_invertible hz).injective).mpr hv.1,hv.2.1,?_⟩
  have hh := hv.2.2
  rw [R.coordMetric_symm,R.coordMetric_apply,R.coordT_push hz] at hh
  exact hh

theorem coord_future (hz : z ∈ SpatialCap.slab) (hv : R.coordMetric z v (R.coordT z) < 0) :
    0 < v.1 := by
  rw [R.coordMetric_symm,R.coordT_pair hz,neg_mul,neg_lt_zero] at hv
  exact pos_of_mul_pos_right hv (lapse_pos (R.slab.timelike _)).le

end UnitSlab

namespace FamilyGeometry
variable {K v₀ : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    {R : UnitSlab true} {ψ : StripCap W R} (G : FamilyGeometry W F R ψ)

variable {z v : Model}

include G in
theorem coordinate_speed (hz : z ∈ SpatialCap.slab)
    (hv : causal (R.coordMetric z) (R.coordT z) v) :
    ‖v.2‖ ≤ F.C₀ * v.1 := by
  let s : R.J := ⟨z.1,hz.1⟩
  have H := G.speed _ _ (Or.inr (R.coord_causal hz hv))
  have hs : mvfderiv A R.P (R.Y z) (R.frame z.1 z.2 v) = v.2 :=
    R.frame_space_read s z.2 v.2 v.1
  have ht : mvfderiv A R.τ (R.Y z) (R.frame z.1 z.2 v) = v.1 :=
    R.frame_time_read s z.2 v.2 v.1
  rwa [hs,ht] at H

include G in
theorem cone (hz : z ∈ SpatialCap.slab) (hv : causal (R.coordMetric z) (R.coordT z) v) :
    ‖v.2‖ < F.cb * v.1 :=
  (G.coordinate_speed hz hv).trans_lt (mul_lt_mul_of_pos_right F.speed
    (R.coord_future hz hv.2.2))

include G in
theorem spatial_positive (hz : z ∈ SpatialCap.slab) (ht : v.1 = 0) (hn : v ≠ 0) :
    0 < R.coordMetric z v v := by
  have hv : v.2 ≠ 0 := fun h => hn (Prod.ext ht h)
  have he : column 0 v.2 = v := Prod.ext ht.symm rfl
  have hh : F.Λ⁻¹ * ‖v.2‖^2 ≤ R.coordMetric z (column 0 v.2) (column 0 v.2) :=
    (G.slice_comparison z hz v.2).1
  rw [he] at hh
  exact (mul_pos (inv_pos.mpr F.Λ_pos) (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le hh

end FamilyGeometry
end Curvature.Registration
