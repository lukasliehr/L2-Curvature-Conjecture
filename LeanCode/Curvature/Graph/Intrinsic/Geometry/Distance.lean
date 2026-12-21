import Curvature.Harmonic.CompactBalls

/-!
# Comparing extended distances using quadratic forms

Both metrics use the same admissible paths. The comparison works
before passing to a connected component, even when the path
families are empty.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Graph.Intrinsic.Geometry
open IsRiemannian (Admissible)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {g h : BilinearField 𝓘(ℝ,E) M}
    (hg : IsRiemannian 𝓘(ℝ,E) g) (hh : IsRiemannian 𝓘(ℝ,E) h)
    {K : ℝ} (hK : 0 < K) (hc : ∀ x v, g x v v ≤ K * h x v v)

include hK hc

theorem path_bound {x y : M} (P : Admissible E x y) :
    ENNReal.ofReal (hg.length P) ≤ ENNReal.ofReal (√K) * ENNReal.ofReal (hh.length P) := by
  rw [← hg.elength_eq_length,← hh.elength_eq_length,hg.elength_eq,hh.elength_eq,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  dsimp only
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),hg.speed_eq,hh.speed_eq,
    ← Real.sqrt_mul hK.le]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hc _ _))

theorem distance_bound (x y : M) : hg.edist x y ≤ ENNReal.ofReal (√K) * hh.edist x y := by
  rw [hh.edist_eq_iInf_length,
    ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hK)).ne'
      ENNReal.ofReal_ne_top]
  exact le_iInf fun P => (hg.edist_le_length P).trans (path_bound hg hh hK hc P)

theorem complete_of_comparison (hcomplete : hg.LengthComplete) : hh.LengthComplete := by
  intro u hu
  apply hcomplete u
  intro ε hε
  have hp := Real.sqrt_pos.mpr hK
  obtain ⟨n,hn⟩ := hu (ε / √K) (div_pos hε hp)
  refine ⟨n,fun i hi j hj => (distance_bound hg hh hK hc (u i) (u j)).trans_lt ?_⟩
  have he := (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).mpr (hn i hi j hj)
  rwa [← ENNReal.ofReal_mul hp.le,mul_div_cancel₀ _ hp.ne'] at he

end Curvature.Graph.Intrinsic.Geometry
