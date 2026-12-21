import Curvature.Graph.Intrinsic.Bounds.Envelope
import Curvature.Graph.Intrinsic.Bounds.Metric

/-!
# Ambient curvature bounds in the label measure

For `st:a15-induced:persistence`, take one common pointwise
metric cap and an integrable envelope for every strictly positive
jet order. The estimates hold for the full arrays, at all graph
points in the working domain.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Intrinsic
open Sobolev (axis)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Strip (metric matrix path maximum)
open Labels (patch working extended)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {ι : Type*} {B : ℕ → ℝ} {P : Input L ι Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : ι) (i : Strip.Index Z)

open CoefficientFormula (form)
open Envelopes (H_le pointCost)

def ceiling (Z : Plan L Λ M) (B : ℕ → ℝ) (j : ℕ) :=
  max (metricCap Λ) (‖form‖ * (pointCost Z B (j+1) + Z.c.jet B 1))

def jetCost (Z : Plan L Λ M) (B : ℕ → ℝ) (j : ℕ) :=
  (jet_factor j (ceiling Z B j)).choose

def ambientCost (Z : Plan L Λ M) (B : ℕ → ℝ) (j : ℕ) :=
  ENNReal.ofReal ((4:ℝ)^(4+j) * (jetCost Z B j * ‖form‖)) * envelopeCost Z B j

def ambientDepth (j : ℕ) := max (max 3 ((j+1)+2)) (envelopeDepth j)

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem ambientCost_finite (Z : Plan L Λ M) (B : ℕ → ℝ) (j : ℕ) : ambientCost Z B j < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top (envelopeCost_finite Z B j)

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem ambientCost_congr (Z : Plan L Λ M) {B B' : ℕ → ℝ} (j : ℕ)
    (h : ∀ a, 3 ≤ a → a ≤ ambientDepth j → B a = B' a) :
    ambientCost Z B j = ambientCost Z B' j := by
  have he : ceiling Z B j = ceiling Z B' j := by
    unfold ceiling
    rw [Envelopes.pointCost_congr Z B (B' := B') (j+1)
      (fun a h₁ h₂ => h a h₁ (h₂.trans (le_max_left _ _))),
      Z.c.jet_congr (B := B) (B' := B') (le_refl 1) (fun _ _ _ => by omega)]
  have hj : jetCost Z B j = jetCost Z B' j := congrArg (fun y => (jet_factor j y).choose) he
  unfold ambientCost
  rw [hj,envelopeCost_congr Z j (B := B) (B' := B')
    (fun a h₁ h₂ => h a h₁ (h₂.trans (le_max_right _ _)))]

theorem test (j : ℕ) {t : ℝ} (ht : t ∈ Strip.times Z) (x : X) :
    Test (ceiling Z B j) (‖form‖ * envelope O α i j x) (2+j)
      (metric O α i) (path O α i (t,x)) := by
  obtain ⟨hl,hu⟩ := form_bounds (Z.D.metric_region O.W.Q α (Strip.key Z i)
    (Strip.path_mem O α i ht x))
  refine ⟨mul_nonneg form.opNorm_nonneg (envelope_nonneg O α i j x),?_,
    hl.trans (le_max_left _ _),hu.trans (le_max_left _ _),?_⟩
  · exact (mul_le_mul_of_nonneg_left (add_le_add (H_le O α i (j+1) x)
      (Strip.maximum_le O α i (le_refl 1) x)) form.opNorm_nonneg).trans (le_max_right _ _)
  · intro l h₁ h₂
    exact (directional_bound O α i l ht x).trans
      (mul_le_mul_of_nonneg_left (envelope_ge O α i j h₁ h₂ x) form.opNorm_nonneg)

private theorem array_le {j : ℕ} (u : EuclideanSpace ℝ (Fin (4+j) → Fin 4))
    {D : ℝ} (h : ∀ a, ‖u a‖ ≤ D) : ‖u‖ ≤ (4:ℝ)^(4+j) * D := by
  calc
    ‖u‖ ≤ ∑ a, ‖u a‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    _ ≤ ∑ _a : Fin (4+j) → Fin 4, D := Finset.sum_le_sum fun a _ => h a
    _ = _ := by simp [nsmul_eq_mul]

theorem ambient_pointwise (f : X → ℝ) (j : ℕ) {x : X} (ht : f x ∈ Strip.times Z) :
    ‖ambient O α i f j x‖ ≤ (4:ℝ)^(4+j) * (jetCost Z B j * ‖form‖) *
      envelope O α i j x := by
  have hh := (jet_factor j (ceiling Z B j)).choose_spec.2 (FirstJets.metric_on O α i)
    (Strip.path_mem O α i ht x) (test O α i j ht x)
  rw [mul_assoc,mul_assoc]
  refine array_le _ fun a => ?_
  rw [ambient_apply]
  refine le_trans (ContinuousMultilinearMap.le_opNorm _ _) ?_
  simp only [Function.comp_apply,Sobolev.norm_axis,Finset.prod_const_one,mul_one]
  exact hh

theorem ambient_bound {f : X → ℝ} (ht : ∀ x ∈ working Z.selection i, f x ∈ Strip.times Z)
    (j : ℕ) :
    eLpNorm (ambient O α i f j) 2 (patch Z.selection i).μ ≤ ambientCost Z B j := by
  have he : ∀ᵐ x ∂(patch Z.selection i).μ, ‖ambient O α i f j x‖ ≤
      ((4:ℝ)^(4+j) * (jetCost Z B j * ‖form‖)) * ‖envelope O α i j x‖ := by
    filter_upwards [ae_restrict_mem (working Z.selection i).isOpen.measurableSet] with x hx
    rw [Real.norm_of_nonneg (envelope_nonneg O α i j x)]
    exact ambient_pointwise O α i f j (ht x hx)
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 2).trans
    (mul_le_mul_right (envelope_bound O α i j) _)

end Curvature.Graph.Intrinsic
