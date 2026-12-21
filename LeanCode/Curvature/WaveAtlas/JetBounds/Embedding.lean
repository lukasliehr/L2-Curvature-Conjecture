import Curvature.Einstein.Filled.Ordered
import Curvature.Sobolev.RealEmbedding

/-!
# Pointwise bounds of ordered jets

For `st:a15-collar:wave`, the embedding of the real Fourier
H² space is applied with the entire array as target. Uniqueness
of continuous representatives recovers the given field at
every point with one constant for all array sizes.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas.JetBounds

open Einstein.Filled.Ordered (RealBound array)
open Sobolev (Hs)

def factor := (Sobolev.embeddingConstant 3 2).toReal

theorem factor_nonneg : 0 ≤ factor := ENNReal.toReal_nonneg

theorem pointwise {i : ℕ} {aW D : ℝ} {G : Einstein.X → Einstein.Sym 4}
    (h : RealBound i 2 (by norm_num) (Icc (-aW) aW) G D)
    {t : ℝ} (ht : t ∈ Icc (-aW) aW) (x : Einstein.SpatialVector)
    (hc : Continuous (array i G t)) : ‖array i G t x‖ ≤ factor * D := by
  obtain ⟨w,_,hw⟩ := h
  have he := Hs.realRepresentative_unique (by norm_num) (w t) hc (hw t ht).1.symm
  rw [he]
  exact (Hs.realRepresentative_bound (by norm_num) (w t) x).trans
    (mul_le_mul_of_nonneg_left (hw t ht).2 factor_nonneg)

end Curvature.WaveAtlas.JetBounds
