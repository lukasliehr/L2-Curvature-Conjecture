import Curvature.Optical.Massive.Correction.Increment.Trace

/-! # Uniform L² estimate on the coefficient derivative -/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction.Increment

open Sharp (X Cutoff)
open Heat.Parameter (Time)
open Sobolev (Gradient)
open CutTrace (Base Pair entry first second source)
open Commutator (connection K)
open FaceTraces.Inputs (fourCost fourCost_nonneg)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {C₀ h η s N : ℝ} (H : Face C₀ h η s E M) (hc : h + η ≤ (2*C₀)⁻¹) (χ : Cutoff)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (D : Block W)
    (t : Time s) {w : X → W} {p : X → Gradient 2 W}

local notation "G" => H.toSetting

def cost (C₀ : ℝ) (D : Block W) :=
  2 * (2 * C₀ * fourCost C₀ * (4 + ‖D.S‖) + 4 * C₀ * (fourCost C₀)^2 * ‖D.S‖)

theorem cost_nonneg (h₀ : 1 ≤ C₀) : 0 ≤ cost C₀ D := by
  have hh := fourCost_nonneg h₀
  unfold cost
  positivity

include hc in
theorem covariant_bound (hw : Bound ⊤ w N) (hp : Bound 4 p N) (i : Pair) :
    Bound 4 (fun x => covariant G D i (w x) (p x) (t,x)) ((4+‖D.S‖) * N) := by
  have he (j) := (frame_bound H hc t i j).smul (r := 4) (hp.entry j)
  have hs := (connection_bound H hc t i).smul (r := 4) (hw.operator D.S)
  apply ((Bound.sum he (by norm_num)).add hs (by norm_num)).mono
  exact le_of_eq (by ring)

include hc χ in
theorem rate_bound (hw : Bound ⊤ w N) (hp : Bound 4 p N) (i : Pair) :
    Bound 2 (fun x => rate G D i (w x) (p x) (t,x))
      ((2 * C₀ * fourCost C₀ * (4+‖D.S‖) + 4*C₀*(fourCost C₀)^2 * ‖D.S‖) * η * N) := by
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have he (j) := (K_bound H hc χ t i j).smul (r := 2) (covariant_bound H hc D t hw hp j)
  have hr := (residual_bound H hc χ t i).smul (r := 2) (hw.operator D.S)
  apply ((Bound.sum he (by norm_num)).neg.add hr (by norm_num)).mono
  have hη := (H.slices t).size
  have h₀ := H.one
  have hh := hw.nonneg
  have hη₀ := hη.1
  have ha := mul_le_mul_of_nonneg_left hη.2
    (by positivity : 0 ≤ 4*C₀*(fourCost C₀)^2 * ‖D.S‖ * η * N)
  linarith only [ha]

include hc χ in
theorem rates_bound (hw : Bound ⊤ w N) (hp : Bound 4 p N) :
    Bound 2 (fun x => rates G D (w x) (p x) (t,x)) (cost C₀ D * η * N) := by
  rw [cost,mul_assoc (2:ℝ),mul_assoc (2:ℝ)]
  apply Bound.list _ (by norm_num)
  exact rate_bound H hc χ D t hw hp

end Curvature.Optical.Massive.Correction.Increment
