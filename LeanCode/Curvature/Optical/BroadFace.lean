import Curvature.Optical.BroadFace.Norms

/-!
# Broad-face data

Definition `st:fm096-1:broad-face`. The time-preserving chart covers the
whole level in the maximal vacuum normal product. Its initial oriented
frame, ordinary bounds, ray estimates and coordinate estimates are kept
separate. No parallel frame on the slab is assumed.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical

open Sharp (X)
open Sharp.Frame (Basis₂)
open Heat.Plane (Mat)

structure BroadFace (s η h K₀ Λ : ℝ) (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    extends BroadFace.Chart s Λ E M where
  size : η ∈ Ioc 0 1
  ray_size : h ∈ Icc 0 1
  one_le_K₀ : 1 ≤ K₀
  lapse_bound : eLpNorm (toChart.length (BroadFace.Chart.dP toChart.n)) ⊤ (Sharp.slab s) ≤
    ENNReal.ofReal (K₀ * η)
  ray : toChart.Q toChart.χ ≤ ENNReal.ofReal h
  ordinary_bound :
    toChart.ordinary toChart.χ + toChart.ordinary toChart.zeta +
      toChart.ordinary toChart.kappaBar ≤ ENNReal.ofReal (K₀ * η)
  e : X → Basis₂
  smooth : ∀ i, ContDiff ℝ ∞ (fun y => e y i)
  ortho : ∀ y i j, (toChart.P 0).g y (e y i) (e y j) = if i = j then 1 else 0
  oriented : ∀ y : X, let z : ℝ × X := (0,y)
    let p := toChart.Φ z
    Bel.volume (d.flat p (toChart.mem (toChart.initial y))) (o.fibre p)
      ![d.T p,d.V p,(0,toChart.Z z (e y 0)),(0,toChart.Z z (e y 1))] = 1
  initial_bound : toChart.initialSize e ≤ ENNReal.ofReal (K₀ * η)

namespace BroadFace

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M)

abbrev initialMatrix : X → Mat := Chart.initialMatrix H.e

theorem metric_initial : eLpNorm (fun y => (H.P 0).matrix y - 1) ⊤ volume ≤
    ENNReal.ofReal (K₀ * η) :=
  le_trans (le_trans (le_trans le_self_add le_self_add) le_self_add) H.initial_bound

theorem frame_initial : eLpNorm (fun y => H.initialMatrix y - 1) ⊤ volume ≤
    ENNReal.ofReal (K₀ * η) :=
  le_trans (le_trans le_add_self le_self_add) H.initial_bound

end BroadFace
end Curvature.Optical
