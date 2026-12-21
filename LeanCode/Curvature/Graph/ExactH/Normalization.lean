import Curvature.Graph.ExactH.Direct

/-!
# Normalization by the inverse metric in the direct chart

The conormal annihilates the tangent graph and has value one on
the time axis. Its inverse-metric square is strictly negative. The
positive root fixes the future sign.

See `st:graph-a:exact-H`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph
open Sobolev (axis)

variable {G : MetricField} {Z : WaveMap} {z : Param} {p : Slope}
    {O : Set Einstein.X} {V : Set Param} {Ω : Set X} {f : X → ℝ} {x : X}

open Einstein (spacetime point spacePart)

def ell (p : Slope) : Einstein.X →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 - p.comp
    ((ContinuousLinearMap.snd ℝ ℝ X).comp spacetime.symm.toContinuousLinearMap)

theorem ell_apply (p : Slope) (u : Einstein.X) : ell p u = conormal p u := rfl

variable {s : ℝ} (hG : Chart.IsMetricOn G O)
    (ht : ∀ y ∈ O, G y (axis 0) (axis 0) < 0)
    (hy : point s x ∈ O) (hp : (directH G x s p).PosDef)

include hG hy hp in
theorem direct_normal :
    normal G spacetime (s,x) p =
      (-directFactor G x s p) • (G (point s x)).inverse (ell p) := by
  apply (hG.invertible _ hy).injective
  rw [map_smul,(hG.invertible _ hy).self_apply_inverse]
  exact ContinuousLinearMap.ext (direct_lower hG hy hp)

include hG ht hy hp in
theorem direct_normalization :
    let a := directFactor G x s p
    let d := -ell p ((G (point s x)).inverse (ell p))
    0 < d ∧ a = (Real.sqrt d)⁻¹ := by
  intro a d
  have ha : 0 < a := directFactor_pos hG ht hy hp
  have hn := normal_unit (Z := spacetime) (z := (s,x)) (p := p) hG hy
    (by rw [direct_time]; exact ht _ hy) (by rwa [direct_induced])
  change G (point s x) (normal G spacetime (s,x) p) (normal G spacetime (s,x) p) = -1 at hn
  rw [direct_lower hG hy hp,← ell_apply,direct_normal hG hy hp,map_smul,smul_eq_mul] at hn
  have he : a ^ 2 * d = 1 := by unfold a d; nlinarith
  have hd : d = (a⁻¹)^2 := by rw [inv_pow]; exact eq_inv_of_mul_eq_one_right he
  rw [hd,Real.sqrt_sq (inv_nonneg.mpr ha.le),inv_inv]
  exact ⟨by positivity,rfl⟩

end Curvature.Graph
