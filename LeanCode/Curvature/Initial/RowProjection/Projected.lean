import Curvature.Initial.RowProjection.Instances

/-!
# Projected spatial gradient as an ambient vector

The three raised probes recover exactly the Cartesian components
of the projected metric gradient. Taking the square sums after
differentiation gives the ambient H¹ bound in the Fourier convention.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowProjection
open Angular (Sphere Space planeAt)
open AngularChain (d)
open CapArea (frame)
open Sobolev (Gradient axis classicalGradient)
open StructuredSymbol (Pair)
open DiagonalCaps (Geometry H1real)
open RowFields (lower upper unit projection axis_le grad_pair)
open ForcedStrip.Low (symbolLength symbols)
open ForcedStrip.VectorTrace.Elliptic (form_le)
open SelectedCartesian (sum3 on_axes)
open Double (Metric Phase)
local notation "J" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {P : Pair} {u : Space × Sphere → ℝ} {W : ℝ}

theorem dual_component (P : Pair) (w : Sphere) (f : Space → ℝ) (i : Fin 3) (x : Space) :
    component P (dual P i) w f x = (P.G.phase w).leafGrad f x i := by
  let M := P.G.metric
  let p := P.G.phase w
  have hx : x ∈ M.Ω := mem_univ x
  change fderiv ℝ f x (p.project x (raised P i x)) = p.project x (M.grad f x) i
  rw [← M.gradient_pair hx,← pair_raised P i,Phase.project_apply,Phase.project_apply,
    map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,M.symmetric hx (M.grad f x) (raised P i x),
    M.symmetric hx (M.grad f x) (p.N x),M.symmetric hx (raised P i x) (p.N x),mul_comm]

private theorem combine {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {f : Space → E}
    {g : Fin 3 → Space → F} (hc : ∀ i, Continuous (g i))
    (hf : ∀ x, ‖f x‖ ^ 2 = ∑ i, ‖g i x‖^2) {a : ℝ≥0∞}
    (hh : ∀ i, eLpNorm (g i) 2 volume ≤ a) : eLpNorm f 2 volume ≤ 3*a := by
  let A := fun i x => ‖g i x‖
  refine (eLpNorm_mono (g := ∑ i, A i) (fun x => ?_)).trans
    ((eLpNorm_sum_le (s := Finset.univ) (fun i _ => (hc i).norm.aestronglyMeasurable)
      (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ((Finset.sum_le_sum (fun i _ =>
        (eLpNorm_norm (f := g i)).trans_le (hh i))).trans_eq (by simp)))
  rw [Finset.sum_apply,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [hf]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

namespace Family
variable (h : Family P u W) (w : Sphere)
local notation "V" => Double.Phase.leafGrad (P.G.phase w) (slice u w)
local notation "b" => spatialCost P.C₁ * W
include h

theorem projected_h1 :
    H1real V ≤ ENNReal.ofReal (6 * spatialCost P.C₁ * W) := by
  let v := fun i x => V x i
  have hh (i : Fin 3) : RowForms.Bound (v i) b := by
    have he : v i = component P (dual P i) w (slice u w) := (funext (dual_component P w _ i)).symm
    rw [he]
    exact h.bound (dual P i) w
  have hv : ContDiff ℝ (∞:ℕ∞ω) V := (contDiff_piLp 2).mpr fun i => (hh i).smooth
  have h₀ : eLpNorm V 2 volume ≤ 3 * ENNReal.ofReal b :=
    combine (g := v) (fun i => (hh i).smooth.continuous)
      (fun x => PiLp.norm_sq_eq_of_L2 _ (V x)) (fun i => (hh i).value)
  have hg (i) := (Cap.gradient_smooth (hh i).smooth).continuous
  have h₁ : eLpNorm (classicalGradient V) 2 volume ≤ 3 * ENNReal.ofReal b := by
    refine combine (g := fun i => classicalGradient (v i)) hg ?_ (fun i => (hh i).gradient)
    intro x
    have he (j i : Fin 3) : classicalGradient (v i) x j = classicalGradient V x j i :=
      PhysicalTransfer.gradient_map hv (EuclideanSpace.proj i) x j
    simp only [PiLp.norm_sq_eq_of_L2,he]
    rw [Finset.sum_comm]
  refine (SelectedCartesian.h1 (hv.of_le (by simp)) h₀ h₁).trans_eq ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),ENNReal.ofReal_ofNat]
  ring

end Family

end Curvature.Initial.RowProjection
