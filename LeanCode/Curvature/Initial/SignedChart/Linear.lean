import Curvature.Initial.SignedChart.Sign
import Curvature.Initial.SeedChart.Basic

/-!
# Euclidean realization of each scalar and angular covector

Use the Riesz representative on the actual tangent plane. The
two terms are orthogonal, so the resulting equivalence preserves
the Euclidean product norm with the round dual norm on the
second summand.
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

open SeedChart (sharp sharp_norm sharp_tangent Result)

def embed (w : Sphere) : PhaseSpace w →ₗᵢ[ℝ] Ambient where
  toFun z := z.fst • w.val + sharp w z.snd
  map_add' z v := by
    change (z.fst + v.fst) • w.val + sharp w (z.snd + v.snd) = _
    rw [add_smul,map_add]
    abel
  map_smul' c z := by
    change (c * z.fst) • w.val + sharp w (c • z.snd) = c • (z.fst • w.val + sharp w z.snd)
    rw [smul_add,map_smul,mul_smul]
  norm_map' z := by
    change ‖z.fst • w.val + sharp w z.snd‖ = ‖z‖
    refine (sq_eq_sq₀ (norm_nonneg (z.fst • w.val + sharp w z.snd)) (norm_nonneg z)).mp ?_
    rw [norm_add_sq_real,real_inner_smul_left,sharp_tangent,norm_smul,norm_eq_of_mem_sphere,
      sharp_norm,WithLp.prod_norm_sq_eq_of_L2]
    ring

theorem onto (w : Sphere) : Function.Surjective (embed w) := by
  intro v
  let L := InnerProductSpace.toDual ℝ (planeAt w) (CapArea.project w v)
  have he : sharp w L = (CapArea.project w v).val := by
    change ((InnerProductSpace.toDual ℝ (planeAt w)).symm
      (InnerProductSpace.toDual ℝ (planeAt w) (CapArea.project w v))).val = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  refine ⟨WithLp.toLp 2 (⟪w.val,v⟫,L),?_⟩
  change ⟪w.val,v⟫ • w.val + sharp w L = v
  rw [he,Coercivity.project_apply]
  abel

theorem injective (w : Sphere) : Function.Injective (embed w) := by
  intro x y he
  refine sub_eq_zero.mp (norm_eq_zero.mp ?_)
  refine ((embed w).norm_map (x-y)).symm.trans ?_
  change (embed w).toLinearMap x = (embed w).toLinearMap y at he
  change ‖(embed w).toLinearMap (x-y)‖ = 0
  rw [map_sub,he,sub_self,norm_zero]

def iso (w : Sphere) : PhaseSpace w ≃ₗᵢ[ℝ] Ambient :=
  { LinearEquiv.ofBijective (embed w).toLinearMap
      ⟨injective w,onto w⟩ with norm_map' := fun z => (embed w).norm_map z }

theorem iso_apply (w : Sphere) (z : PhaseSpace w) :
    iso w z = z.fst • w.val + sharp w z.snd := rfl

theorem first_coordinate (w : Sphere) (z : PhaseSpace w) :
    (innerSL ℝ w.val) (iso w z) = z.fst := by
  rw [iso_apply,innerSL_apply_apply,inner_add_right,sharp_tangent,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
  ring

include hs

theorem identify (σ : Sign) (w : Sphere) (x : Ambient) :
    iso w (phaseMap (signed u σ) w x) = Φ u (argument σ w) x := by
  rw [← reflected hs,SeedChart.chart_formula (smooth hs σ)]
  rfl

theorem scalar (σ : Sign) (w : Sphere) (x : Ambient) :
    signed u σ (x,w) = (innerSL ℝ w.val) (Φ u (argument σ w) x) := by
  rw [← identify hs,first_coordinate]
  rfl

def diffeo (σ : Sign) (w : Sphere) (h : Result u (argument σ w) b) :
    Ambient ≃ₘ[ℝ] PhaseSpace w :=
  h.diffeomorph.trans (iso w).symm.toContinuousLinearEquiv.toDiffeomorph

theorem diffeo_eq (σ : Sign) (w : Sphere) (h : Result u (argument σ w) b) :
    ⇑(diffeo σ w h) = phaseMap (signed u σ) w := by
  funext x
  apply (iso w).injective
  change iso w ((iso w).symm (Φ u (argument σ w) x)) = _
  rw [LinearIsometryEquiv.apply_symm_apply,identify hs]

end Curvature.Initial.SignedChart
