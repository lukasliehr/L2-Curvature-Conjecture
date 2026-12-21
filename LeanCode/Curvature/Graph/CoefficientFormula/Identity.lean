import Curvature.Graph.CoefficientFormula.Fields
import Curvature.Graph.SpatialFlow.Rows

/-!
# Evaluation on the actual wave chart

For `st:fd030-3:coefficients`, the untraced expression and its
trace are identities on the open flow box. Thus time and slope
derivatives of the trace may be read from the linear coefficient
maps, including at a face of the shorter closed strip.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
open scoped Curvature.Graph.SpatialFlow
noncomputable section

namespace Curvature.Graph.CoefficientFormula

open Sobolev (axis)
open Einstein (point Sym)
open FirstJets (Jet E N V U gram)
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 512

open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Strip (metric matrix path key)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N₀ : ℕ} {L : Layout Y r R N₀}
    {ι : Type*} {b : ℕ → ℝ} {P : Input L ι Λ M b} {Z : Plan L Λ M}
    (O : Output Z P) (α : ι) (i : Strip.Index Z) {t : ℝ}

theorem form_derivative (ht : t ∈ Ioo (-Z.c.T) Z.c.T) (x : X) :
    fderiv ℝ (metric O α i) (path O α i (t,x)) = form.comp (one O α i (t,x)) := by
  have hd := ((Z.D.metric_smooth O.W.Q α (key Z i)).contDiffAt
    ((isOpen_openSlab _).mem_nhds (FirstJets.path_mem_open O α i ht x))).differentiableAt (by simp)
  exact (form.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv

theorem lowered (ht : t ∈ Ioo (-Z.c.T) Z.c.T) (x : X) (v w n : Einstein.X) :
    let y := path O α i (t,x)
    metric O α i y n (Chart.christoffel (metric O α i) y v w) =
      Chart.koszul (form.comp (one O α i (t,x))) v w n := by
  have hm := FirstJets.metric_on O α i
  dsimp only
  rw [hm.symm _ (FirstJets.path_mem_open O α i ht x),hm.christoffel_lower (FirstJets.path_mem_open O α i ht x),
    form_derivative O α i ht x]
  rfl

theorem secondForm_eq (ht : t ∈ Ioo (-Z.c.T) Z.c.T) (x : X) (p : Slope) (H : Hess) :
    secondForm (metric O α i) (path O α i) (t,x) p H =
      untraced (FirstJets.entry O α i (t,x) p)
        (H,SpatialFlow.R O α i (t,x),one O α i (t,x)) := by
  apply PiLp.ext
  rintro ⟨j,k⟩
  rw [untraced_apply]
  simp only [secondForm,WithLp.ofLp_toLp,secondJet]
  rw [map_add,lowered O α i ht x,FirstJets.normal_eq O α i ht x p,
    FirstJets.tangent_eq O α i ht x p j,FirstJets.tangent_eq O α i ht x p k,
    FirstJets.timeVector_eq O α i ht x,SpatialFlow.spatial_second O α i ht x,
    SpatialFlow.mixed_second O α i ht x,SpatialFlow.mixed_second O α i ht x,
    SpatialFlow.mixed_second O α i ht x,FirstJets.space_eq O α i ht x,
    FirstJets.space_eq O α i ht x]
  have h₀ : fderiv ℝ (path O α i) (t,x) (1,0) =
      V (matrix O α i (path O α i (t,x))) := FirstJets.timeVector_eq O α i ht x
  rw [h₀]
  rfl

theorem jetMean_eq (ht : t ∈ Ioo (-Z.c.T) Z.c.T) (x : X) (p : Slope) (H : Hess) :
    jetMean (metric O α i) (path O α i) (t,x) p H =
      leading O α i x (t,p) H + lower O α i x (t,p) := by
  rw [secondForm_trace,secondForm_eq O α i ht x p H,FirstJets.induced_eq O α i ht x p,
    ← traced_apply,split]
  rfl

theorem jetMean_germ (ht : t ∈ Ioo (-Z.c.T) Z.c.T) (x : X) (p : Slope) (H : Hess) :
    (fun w : ℝ × Slope => jetMean (metric O α i) (path O α i) (w.1,x) w.2 H)
      =ᶠ[𝓝 (t,p)] fun w => leading O α i x w H + lower O α i x w :=
  (continuousAt_fst.eventually (isOpen_Ioo.eventually_mem ht)).mono
    fun w hw => jetMean_eq O α i hw x w.2 H

end Curvature.Graph.CoefficientFormula
