import Curvature.Graph.SpatialFlow.Bounds

/-!
# Spatial derivatives of the normal flow

Step 3 of Lemma 28.22 (`st:fd030-3:coefficients`). The formulas
in `P_time_coeff` and `R_time_coeff` hold on the full open strip
and so can be differentiated at either face of the shorter closed
strip. `spatial_second` and `mixed_second` give the corresponding
rows of the spacetime Hessian, and `R_bound` retains the time
width and the two local metric envelopes.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.SpatialFlow

open Harmonic (X)
open WaveAtlas (Layout)
open WaveAtlas.Construction (Plan Output)
open Einstein (point spacetime)
open FirstJets (U)

local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R₀ Λ M : ℝ} {N : ℕ} {L : Layout Y r R₀ N}
    {A : Type*} {B : ℕ → ℝ} {P : WaveAtlas.Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A) (i : Strip.Index Z) {t : ℝ}

local notation "J" => Ioo (-Z.c.T) Z.c.T
local notation "D" => Einstein.NormalFlow.box Z.c.T univ

theorem P_germ (ht : t ∈ Strip.times Z) (x : X) :
    deriv (fun s => FirstJets.P O α i (s,x)) =ᶠ[𝓝 t]
      fun s => Plinear (data O α i (s,x))
        (fderiv ℝ (Strip.matrix O α i) (Strip.path O α i (s,x))) :=
  (isOpen_Ioo.eventually_mem (Strip.time_flow Z ht)).mono
    fun _ hs => P_time_coeff O α i hs x

theorem R_germ (ht : t ∈ Strip.times Z) (x : X) :
    deriv (fun s => R O α i (s,x)) =ᶠ[𝓝 t]
      fun s =>
        let z := Strip.path O α i (s,x)
        let G := Strip.matrix O α i
        let c := data O α i (s,x)
        Rlinear c (fderiv ℝ (fderiv ℝ G) z) +
          Rquadratic c (fderiv ℝ G z) (fderiv ℝ G z) :=
  (isOpen_Ioo.eventually_mem (Strip.time_flow Z ht)).mono
    fun _ hs => R_time_coeff O α i hs x

end Curvature.Graph.SpatialFlow
