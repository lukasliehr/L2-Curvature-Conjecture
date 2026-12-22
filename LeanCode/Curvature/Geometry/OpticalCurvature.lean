import Curvature.Geometry.OpticalCurvature.Ricci

/-!
# Curvature trace on the optical screen

Lemma `st:fd010-2:curvature-trace`. The two normal terms
cancel by skewness in the two pairs of curvature slots.
The screen trace therefore computes the Ricci contraction
of the very same generator.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Phase
open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {U : Set (I × M)}
    (f : Phase a U) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


theorem alpha_symm (p : I × M) (x y : TangentSpace A p) :
    letI := tangent_finite A p
    bilinear (f.alpha p) x y = bilinear (f.alpha p) y x := by
  letI := tangent_finite A p
  rw [f.alpha_apply,f.alpha_apply,a.smooth.pair_symmetry]

theorem alpha_diagonal (p : I × M) (x : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.alpha p) x x =
      a.metric p (a.smooth.ricciEndomorphism p (f.L p) (f.L p) x.val) x.val := by
  letI := tangent_finite A p
  rw [f.alpha_apply,Screen.proj_eq _ x.property,a.smooth.ricciEndomorphism_pair,
    a.smooth.four_swap_first (f.L p),a.smooth.four_swap_last x.val,neg_neg]

theorem curvature_normal_cancel (p : I × M) :
    let B := a.smooth.ricciEndomorphism p (f.L p) (f.L p)
    a.metric p (B (a.T p)) (a.T p) = a.metric p (B (f.N p)) (f.N p) := by
  intro B
  have he (v z : TangentSpace A p) :
      a.metric p (B v) z = a.smooth.four p v (f.L p) z (f.L p) :=
    a.smooth.ricciEndomorphism_pair v (f.L p) z (f.L p)
  have ht : a.metric p (B (f.L p)) (a.T p) = 0 := by
    rw [he]
    have h := a.smooth.four_swap_first (p := p) (f.L p) (f.L p) (a.T p) (f.L p)
    linarith only [h]
  have hn : a.metric p (B (f.N p)) (f.L p) = 0 := by
    rw [he]
    have h := a.smooth.four_swap_last (p := p) (f.N p) (f.L p) (f.L p) (f.L p)
    linarith only [h]
  have hl : f.L p = a.T p + f.N p := rfl
  rw [hl,map_add,map_add,add_apply] at ht
  rw [hl,map_add] at hn
  linarith only [ht,hn]

theorem alpha_trace (hp : p ∈ U) :
    f.screen.trace f.alpha p = a.smooth.ricciValue p (f.L p) (f.L p) := by
  letI := tangent_finite A p
  have hs := f.screen.validAt hp
  obtain ⟨e,he⟩ := hs.ortho
  rw [f.screen.trace_eq,hs.trace_sum he,← a.smooth.ricciEndomorphism_trace,
    f.signed_trace hp he]
  simp only [ContinuousLinearMap.coe_coe,f.alpha_diagonal]
  have hc := f.curvature_normal_cancel p
  dsimp only at hc
  rw [hc,neg_add_cancel,zero_add]

end Curvature.Optical.Phase
