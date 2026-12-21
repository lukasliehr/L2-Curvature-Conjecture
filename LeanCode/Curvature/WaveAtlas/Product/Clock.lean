import Curvature.WaveAtlas.Product.Split

/-!
# The clock and time orientation on the open normal product

On the open product the positive time vector is future and the
clock gradient is its negative reciprocal-square lapse multiple.
-/

open Filter Set Manifold IsManifold Module TopologicalSpace
open scoped ContDiff Manifold Topology Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open NormalFoliation (box box_source box_target box_atlas time leaf_deriv Data)
open NormalFoliation.Data (timeField)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] {a : ℝ}

theorem clock_smooth : ContMDiff A₄ 𝓘(ℝ,ℝ) ∞ (clock (a := a) (Y := Y)) := by
  intro p
  let c := box p.1 (chartAt X p.2)
  have hc := box_atlas p.1 (chart_mem_maximalAtlas (I := S) (n := ∞) p.2)
  have hp : p ∈ c.source := mem_chart_source (ℝ × X) p
  exact ((ContinuousLinearMap.fst ℝ ℝ X).contDiff.contMDiff.contMDiffAt).comp p
    (contMDiffAt_of_mem_maximalAtlas hc hp)

theorem clock_deriv (p : OpenSlab a Y) (v : TangentSpace A₄ p) :
    mvfderiv A₄ clock p v = (v : ℝ × X).1 := by
  let c := box p.1 (chartAt X p.2)
  have hχ := chart_mem_maximalAtlas (I := S) (n := ∞) p.2
  have hc := box_atlas p.1 hχ
  have hp : p ∈ c.source := mem_chart_source (ℝ × X) p
  let L := ContinuousLinearMap.fst ℝ ℝ X
  have h₁ : MDifferentiableAt A₄ 𝓘(ℝ,ℝ) L (c p) := L.differentiableAt.mdifferentiableAt
  have h₂ : MDifferentiableAt A₄ A₄ c p :=
    (contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp)
  have he := mfderiv_comp_apply p h₁ h₂ v
  rw [mfderiv_eq_fderiv,L.fderiv] at he
  have hfst := congrArg Prod.fst (NormalFoliation.box_deriv p.1 hχ hp v)
  exact he.trans hfst

theorem past (d : Data (E := X) (interval a) Y) (p : OpenSlab a Y) :
    Curvature.gradient A₄ d.metric clock p =
      -((d.lapseValue p)^2)⁻¹ • timeField X p := by
  apply d.smooth.nondegenerate p
  ext1 v
  rw [d.smooth.gradient_pairing,clock_deriv,map_smul,smul_apply,smul_eq_mul,d.metric_apply]
  have hn := (d.lapse_pos p).ne'
  have hz : d.h p.1 p.2 (0:X) = 0 := map_zero _
  simp only [timeField,time,mul_one,hz,zero_apply,add_zero]
  change (v : ℝ × X).1 =
    -((d.lapseValue p)^2)⁻¹ * (-(d.lapseValue p)^2 * (v : ℝ × X).1)
  field_simp

theorem time_future (d : Data (E := X) (interval a) Y) (p : OpenSlab a Y) :
    d.orientation.future p (timeField X p) := by
  have ht := (d.time_time p).trans_lt (neg_neg_of_pos (sq_pos_of_pos (d.lapse_pos p)))
  exact ⟨ht,ht⟩

theorem gradient_past (d : Data (E := X) (interval a) Y) (p : OpenSlab a Y) :
    d.orientation.future p (-Curvature.gradient A₄ d.metric clock p) := by
  rw [past,neg_smul,neg_neg]
  have hl := d.lapse_pos p
  constructor
  · rw [Timelike,map_smul (d.metric p),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,d.time_time]
    exact mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos (by positivity)))
  · rw [map_smul,smul_apply,smul_eq_mul,d.time_time]
    exact mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos (by positivity))

end Curvature.WaveAtlas
