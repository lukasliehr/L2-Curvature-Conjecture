import Curvature.Measure.Coarea.NullFrame
import Curvature.Bel.Boundary

/-!
# The level sheet as a null boundary

Proposition 30.23(ii) (`sc:coarea:null-measures`). The specified
normal is the actual generator L, and the future unit normal T is
already normalized as the transverse field. Both fields are restricted
to the sheet without changing the ambient tangent space.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Coarea.NullSetting

open Bel.Boundary

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)
    [IsManifold I ∞ M]
local notation "R" => (𝓡∂ 3)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem continuous_restriction {Y : ∀ p : M, TangentSpace I p}
    (hY : SmoothField I Y) (s : ℝ) :
    ContinuousAlong I (Subtype.val : Sheet u s → M) (fun x => Y x.val) := by
  intro a x hx
  obtain ⟨f,U,hf⟩ := hY x.val a hx
  have hx' : x.val ∈ (extChartAt I a).source := hx
  have hc : ContinuousAt (extChartAt I a ∘ (Subtype.val : Sheet u s → M)) x :=
    ((continuousOn_extChartAt a).continuousAt
      ((isOpen_extChartAt_source a).mem_nhds hx')).comp continuous_subtype_val.continuousAt
  have he : (fun p : Sheet u s => chartD I a p.val (Y p.val)) =ᶠ[𝓝 x]
      f ∘ extChartAt I a ∘ Subtype.val := by
    filter_upwards [(continuous_subtype_val.continuousAt (x := x)).preimage_mem_nhds
      ((isOpen_extChartAt_source a).mem_nhds hx'),hc.preimage_mem_nhds
        (hf.isOpen.mem_nhds hf.mem)] with p hp hp'
    exact (hf.eval hp hp').symm
  have h := (hf.smooth.continuousOn.continuousAt (hf.isOpen.mem_nhds hf.mem)).comp (f := extChartAt I a ∘ (Subtype.val : Sheet u s → M)) hc
  exact (h.congr_of_eventuallyEq he).continuousWithinAt

theorem boundarySurface (ho : h.Optical) (s : ℝ) :
    letI := (h.atlas s).charted
    Surface R I g (Subtype.val : Sheet u s → M) (fun x => h.L x.val) := by
  letI := (h.atlas s).charted
  exact ⟨h.dimension,h.metric,(h.atlas s).inclusion,(h.atlas s).immersion,h.L_tangent ho s,
    continuous_restriction h.smooth_L s⟩

theorem normalized (s : ℝ) :
    Normalized (j := (Subtype.val : Sheet u s → M)) g
      (fun x => h.L x.val) (fun x => h.T x.val) :=
  ⟨continuous_restriction h.smooth_T s,fun x => h.L_T x.val⟩

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The measure supplied by the null-boundary construction, on the
given level subtype. This definition also applies to an empty level. -/
def boundaryMeasure (ho : h.Optical) (s : ℝ) : Measure (Sheet u s) :=
  letI := (h.atlas s).charted
  letI := (h.atlas s).manifold
  letI : SecondCountableTopology (Sheet u s) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  (h.boundarySurface ho s).measure (h.normalized s)

end Curvature.Coarea.NullSetting
