import Curvature.Parabolic.Graph.Restart

/-!
# Restart for individual data

Specialize the parameterized construction to the plane of
dimension zero. The height is chosen by the very same energy
fixed point as in the family theorem.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Graph.Reduction
open Sobolev (Domain Hs axis MultiIndex)
open Energy (μ Times realZero realEquation Square)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 6144
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 240000
attribute [local instance 2000] HeatInverse.normedZero

variable {K r M : ℝ} {g k : Field} (c : ℝ)
    (data : Data r g k) (hg : deviation g ≤ η) (hm : size 6 g k ≤ M)
    (v : ∀ j : ℕ, H (j:ℝ))
    (hv : ∀ j, realLower (Nat.cast_nonneg j) 2 ℝ (v j) =
      realLower (by norm_num : (0:ℝ) ≤ ((0:ℕ):ℝ)) 2 ℝ (v 0))
    (hk : ‖v 6‖ ≤ K) (hs : ∀ y, ‖initialSlope (orderSix (v 6)) y‖ ≤ η)

def individual : Family 0 where
  Λ := univ
  isOpen := isOpen_univ
  c := c
  K := K
  r := r
  M := M
  K_nonneg := (norm_nonneg _).trans hk
  r_pos := data.pos
  M_nonneg := (size_nonneg _ _ _).trans hm
  g := fun _ => g
  k := fun _ => k
  joint_smooth := ((data.metric.prodMk data.tensor).comp contDiff_snd).contDiffOn
  data := fun _ _ => data
  small := fun _ _ => hg
  size_le := fun _ _ => hm
  v := fun j _ => v j
  smooth := fun _ => contDiffOn_const
  common := fun j _ _ => hv j
  norm_le := fun _ _ => hk
  slope_le := fun _ _ => hs

include data hg hm hv hk hs in
theorem restart :
    let T := time K r M
    let F := individual c data hg hm v hv hk hs
    let f := F.height 0
    0 < T ∧ T ≤ 1 ∧ ContDiffOn ℝ ∞ f (strip (Icc 0 T)) ∧
    (∀ j, ContDiffOn ℝ ∞ (F.result.sectionAt 0 j 0) (Icc 0 T)) ∧
    (∀ y, f (0,y) = c + rep (v 6) y) ∧
    ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => f (s,y)) (rhs g k f (t,y)) (Icc 0 T) t := by
  intro T F f
  exact ⟨F.T_pos,F.T_le,F.restart.2.2.1 0 (mem_univ _)⟩

end Curvature.Parabolic.Graph.Reduction
