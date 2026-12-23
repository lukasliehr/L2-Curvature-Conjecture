import Curvature.Optical.Lapse.Fields

/-!
# Smooth normal products with an adapted frame

The part shared by the definitions `st:fm109-2:lapse-data`,
`st:fm039-2:graph-connection-bounds` and `st:fm154-4:normal-data`. The metric
`-n² dt² + g` on `[0,s] × ℝ³` is smooth up to both caps, and the orthonormal frame starts with
the unit normal `n⁻¹ ∂_t`.
-/

open Module Set
open scoped ContDiff
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint ChartSpace ChartSmooth)

/-- A smooth metric with positive lapse and zero shift on `[0,s] × ℝ³`, and a smooth adapted
orthonormal frame. -/
structure Framed (s : ℝ) extends Fields s where
  length : 0 < s
  n_pos : ∀ {z}, z ∈ slab s → 0 < n z
  smooth_n : ChartSmooth (slab s) n
  smooth_g : ChartSmooth (slab s) g
  symmetric : ∀ z ∈ slab s, ∀ X Y, g z X Y = g z Y X
  positive : ∀ {z}, z ∈ slab s → ∀ v : ChartSpace, v ≠ 0 → 0 < g z v v
  ortho : ∀ z ∈ slab s, Observer.LorentzFrame (toFields.metric z).toBilinForm (frame z) 0
  adapted : ∀ z ∈ slab s, frame z 0 = toFields.T z
  smooth_e : ∀ i, ChartSmooth (slab s) (toFields.e i)

namespace Framed
variable {s : ℝ} (B : Framed s) {z : ChartPoint}

include B in
theorem unique : UniqueDiffOn ℝ (slab s) := ClosedData.unique B.length

theorem normal (z X : ChartPoint) : B.metric z (B.T z) X = -B.n z * X.1 := by
  by_cases hn : B.n z = 0
  · simp [Fields.metric_apply,Fields.T,hn]
  rw [Fields.metric_apply,Fields.T]
  simp only [map_zero,zero_apply,add_zero]
  field_simp

theorem spatial_time (hz : z ∈ slab s) (i : Fin 3) : (B.e i.succ z).1 = 0 := by
  have hh : B.metric z (B.T z) (B.e i.succ z) = 0 := by
    rw [← B.adapted z hz]
    exact (B.ortho z hz 0 i.succ).trans (if_neg (Ne.symm (Fin.succ_ne_zero i)))
  rw [B.normal] at hh
  exact (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr (B.n_pos hz).ne')

end Framed
end Curvature.Optical.Lapse
