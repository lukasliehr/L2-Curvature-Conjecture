import Curvature.Restart.Selected.Product
import Curvature.Restart.Selected.End

/-!
# Decay of the spatial slope in the moving metric

The original atlas controls the entire end in the initial metric.
Use the lower moving-metric comparison on the raised slope itself.
This keeps the constant of `st:fd205-2:selected` equal to
exp(Ca) times the initial ellipticity cap.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
open scoped Curvature.Weighted.Elliptic Curvature.Graph.Ordered.Banach
noncomputable section

namespace Curvature.Restart.Selected
open Graph
open Graph.Ordered (Parameters Solution)
open Graph.SmoothMap (rep)
open Graph.Clock (graphMap)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "R₁" => 𝓘(ℝ,ℝ)
universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {ι : Type u} {B : ℕ → ℝ} {P : Input L ι Λ M B} {Z : Plan L Λ M}
    {p : Parameters Z} {O : Output Z P} {α : ι} (s : Solution p O α)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open Graph.Clock (spatialGradient)
variable (t : interval.{u,v} p B)

def normSq (y : Y) :=
  let v := spatialGradient (O.charts α).d (f s) (t,y)
  (O.charts α).d.h (f s (t,y)) y v v

theorem normSq_nonneg (y : Y) : 0 ≤ normSq s t y := by
  let v := spatialGradient (O.charts α).d (f s) (t,y)
  change 0 ≤ (O.charts α).d.h (f s (t,y)) y v v
  rcases eq_or_ne v 0 with hz|hz
  · rw [hz,map_zero]
  exact ((O.charts α).d.riemannian _ (f s (t,y)).property).positive _ _ hz |>.le

theorem original_apply {y : Y} (hy : y ∈ L.Φ.source) (v : TangentSpace S y) :
    fderiv ℝ (original s t) (L.Φ y) (Atlas.differential L.end_atlas hy v) =
      (O.charts α).d.h (f s (t,y)) y (spatialGradient (O.charts α).d (f s) (t,y)) v := by
  let G := fun x => (f s (t,x)).val
  have hh : ContMDiff S R₁ 1 G :=
    ((ordered s).height_smooth.comp (NormalFoliation.leaf_smooth t)).of_le (by simp)
  have he := mfderiv_comp_apply y ((ordered s).height_smooth.mdifferentiable (by simp) (t,y))
    ((NormalFoliation.leaf_smooth (E := X) t).mdifferentiable (by simp) y) v
  rw [NormalFoliation.leaf_deriv] at he
  exact ((Ordered.slope_apply hh L.end_atlas hy v).trans he).trans
    ((ordered s).spatial_pairing (O.charts α).d (t,y) v).symm

theorem normSq_bound {y : Y} (hy : y ∈ L.Φ.source) :
    normSq s t y ≤ Real.exp (Z.c.C * Z.c.a) * Λ * ‖fderiv ℝ (original s t) (L.Φ y)‖^2 := by
  let v := spatialGradient (O.charts α).d (f s) (t,y)
  let w := Atlas.differential L.end_atlas hy v
  let b := Real.exp (Z.c.C * Z.c.a)
  let p' := fderiv ℝ (original s t) (L.Φ y)
  have hΛ := zero_lt_one.trans_le P.lower
  have hb : 0 < b := Real.exp_pos _
  have h₀ : Λ⁻¹ * ‖w‖ ^ 2 ≤ P.g α y v v := by
    have hcomp : Harmonic.Comparison (P.g α) L.Φ Λ := (P.controlled α).chart_comparison none
    have hh := hcomp _ (L.Φ.map_source hy) w
    have he : Atlas.coefficients L.Φ (P.g α) (L.Φ y) w w = P.g α y v v := by
      rw [Atlas.coefficients_apply L.end_atlas hy]
      simp only [w,ContinuousLinearEquiv.symm_apply_apply]
    exact hh.1.trans_eq he
  have hh : b⁻¹ * P.g α y v v ≤ normSq s t y := by
    have hm := ((product s).comparison (f s (t,y)) y v).1
    rw [Real.exp_neg] at hm
    exact hm
  have hv : ‖w‖^2 ≤ b * Λ * normSq s t y := by
    rw [mul_comm b,mul_assoc]
    exact (inv_mul_le_iff₀ hΛ).mp (h₀.trans ((inv_mul_le_iff₀ hb).mp hh))
  have he : p' w = normSq s t y := original_apply s t hy v
  have hp := pow_le_pow_left₀ (norm_nonneg _) (p'.le_opNorm w) 2
  rw [he,Real.norm_eq_abs,sq_abs,mul_pow] at hp
  rcases (normSq_nonneg s t y).eq_or_lt with hz|hz
  · rw [← hz]
    positivity
  apply (mul_le_mul_iff_right₀ hz).mp
  exact (show normSq s t y * normSq s t y ≤ ‖p'‖^2 * ‖w‖^2 by rwa [← sq]).trans
    ((mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans_eq (by unfold p' b; ring))

theorem normSq_limit : Tendsto (normSq s t) (cocompact Y) (𝓝 0) := by
  have hd := ((derivative_limit s t).norm.pow 2).const_mul (Real.exp (Z.c.C * Z.c.a) * Λ)
  rw [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hd (Eventually.of_forall (normSq_nonneg s t)) ?_
  filter_upwards [(L.compact_cap R).compl_mem_cocompact] with y hy
  exact normSq_bound s t (not_not.mp hy).1

end Curvature.Restart.Selected
