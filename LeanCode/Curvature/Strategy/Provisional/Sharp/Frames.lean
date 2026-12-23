import Curvature.Strategy.Provisional.Frame

/-!
# The parallel frame of a planar setting on a graph face

For Lemma `st:fd152-2:sharp`. A planar setting in the graph labels starts from the positive cap
frame `γ_g(0)^{-1/2}∂_y` and its frame solves `D_te = 0` for the connection of the face. By
uniqueness of the linear equation it is the parallel frame of the graph branch with these cap
values.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional.FaceChart.PlanarSetting

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.Bootstrap (Root.frame)
open Optical.NormalData (Sign)
open Sharp.Frame (Basis₂)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ D : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}
  {L : PrefixLabels h o} (H : L.Comparison D) {σ : Sign} {θ : Sphere} {c K : ℝ}
  (Q : (L.graphChart σ θ).PlanarSetting c K)

/-- The frame of a planar setting is the parallel frame of the graph branch with the positive cap
values. -/
theorem frame_eq {e : ℝ → R₂ → Basis₂}
    (he : Hodge.Parallel ((L.branch H σ θ).geometry c) e)
    (h₀ : ∀ y, e 0 y = Root.frame ((L.branch H σ θ).P₀ c) y) {t : ℝ} (ht : t ∈ Icc 0 S) (y : R₂) :
    Q.A.e t y = e t y := by
  have hs : ContinuousOn (fun r => -(Q.A.B (r,y))) (Icc 0 S) :=
    (ParameterODE.time_continuous Q.A.connection.continuousOn (mem_univ y)).neg
  have h₁ (i) : ∀ r ∈ Icc 0 S, HasDerivWithinAt (fun r => e r y i) (-(Q.A.B (r,y)) (e r y i))
      (Icc 0 S) r := fun r hr => by
    have hd := he.derivative r hr y i
    have hB : Q.A.B (r,y) = ((L.branch H σ θ).geometry c).A (r,y) :=
      Q.connection_eq H (z := (r,y)) ⟨hr,mem_univ _⟩
    rw [hB]
    exact hd
  have h₂ (i) : ∀ r ∈ Icc 0 S, HasDerivWithinAt (fun r => Q.A.e r y i)
      (-(Q.A.B (r,y)) (Q.A.e r y i)) (Icc 0 S) r := fun r hr => Q.A.basis_time hr y i
  have hi (i) : Q.A.e 0 y i = e 0 y i := by
    rw [h₀ y]
    refine PiLp.ext fun j => ?_
    exact (Q.cap y i j).trans (L.branch_frame H σ θ c y i j).symm
  refine Basis.eq_of_apply_eq fun i => ?_
  exact (ParameterODE.solve_unique T.pos.le hs (u := fun r => Q.A.e r y i) rfl (h₂ i) ht).trans
    (ParameterODE.solve_unique T.pos.le hs (u := fun r => e r y i) (hi i).symm (h₁ i) ht).symm

/-- The planar setting and the Hodge setting of the graph branch have the same frame. -/
theorem frame_setting {t : ℝ} (ht : t ∈ Icc 0 S) (y : R₂) :
    Q.A.e t y = (L.setting H σ θ c).e t y :=
  Q.frame_eq H (L.setting H σ θ c).parallel (L.setting_initial H σ θ c) ht y

end Curvature.Strategy.Provisional.FaceChart.PlanarSetting
