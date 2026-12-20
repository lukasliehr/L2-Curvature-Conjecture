import Curvature.Extension.Radial.RightInverse.Representation
import Curvature.Extension.Classical.Residual.Linear

/-!
# The two complementary source restrictions

For `st:classical-extension:low-properties`, project only at the source
order. A measurable indicator suffices. The correction takes values in a
space with derivatives and is never multiplied by this indicator.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical.Low

open Radial (innerBall Outside ExteriorSource zNorm zMem source source_repr)
open scoped Curvature.Extension.Radial.RightInverse

section Coordinate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem weighted_restrict (u : Z E) :
    MemLp (fun x => p x • innerBallᶜ.indicator u.repr x) 2 volume := by
  have he : (fun x => p x • innerBallᶜ.indicator u.repr x) =
      innerBallᶜ.indicator (fun x => p x • u.repr x) := by
    funext x
    by_cases h : x ∈ innerBallᶜ <;> simp [h]
  rw [he]
  exact (zMem u).indicator (measurableSet_ball.compl)

def outer (u : Z E) : Z E :=
  source (f := innerBallᶜ.indicator u.repr) (weighted_restrict u)

theorem outer_repr (u : Z E) : (outer u).repr =ᵐ[volume] innerBallᶜ.indicator u.repr :=
  source_repr (weighted_restrict u)

theorem outer_vanish (u : Z E) : Outside (outer u).repr := by
  filter_upwards [ae_restrict_of_ae (outer_repr u), ae_restrict_mem
    (μ := (volume : Measure X)) (show MeasurableSet innerBall from measurableSet_ball)] with x he hx
  rw [he, indicator_of_notMem (notMem_compl_iff.mpr hx)]
  rfl

theorem outer_bound (u : Z E) : ‖outer u‖ ≤ ‖u‖ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg u), zNorm, zNorm]
  refine eLpNorm_mono_ae ?_
  filter_upwards [outer_repr u] with x hx
  rw [hx]
  by_cases h : x ∈ innerBallᶜ <;> simp [h]

theorem outer_error (u v : Z E) (hv : Outside v.repr) :
    ‖u - outer u‖ ≤ ‖u - v‖ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), zNorm, zNorm]
  refine eLpNorm_mono_ae ?_
  filter_upwards [outer_repr u, Residual.repr_sub u (outer u), Residual.repr_sub u v,
    (ae_restrict_iff' (s := innerBall) measurableSet_ball).mp hv] with x ho h₁ h₂ hx
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, ho]
  by_cases h : x ∈ innerBall
  · rw [indicator_of_notMem (notMem_compl_iff.mpr h), show v.repr x = 0 from hx h]
  · simp [indicator_of_mem (mem_compl h)]

end Coordinate

def exterior (u : Y) : Y := WithLp.toLp 2 (outer u.fst, outer u.snd)

theorem exterior_vanish (u : Y) : ExteriorSource (exterior u) :=
  ⟨outer_vanish u.fst, outer_vanish u.snd⟩

private theorem pair_le {u v : Y} (h₁ : ‖u.fst‖ ≤ ‖v.fst‖) (h₂ : ‖u.snd‖ ≤ ‖v.snd‖) :
    ‖u‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2 u, WithLp.prod_norm_sq_eq_of_L2 v]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ _) (pow_le_pow_left₀ (norm_nonneg _) h₂ _)

theorem exterior_bound (u : Y) : ‖exterior u‖ ≤ ‖u‖ :=
  pair_le (outer_bound u.fst) (outer_bound u.snd)

theorem exterior_error (u v : Y) (hv : ExteriorSource v) : ‖u - exterior u‖ ≤ ‖u - v‖ :=
  pair_le (outer_error u.fst v.fst hv.1) (outer_error u.snd v.snd hv.2)

end Curvature.Extension.Classical.Low
