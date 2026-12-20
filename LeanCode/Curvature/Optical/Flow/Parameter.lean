import Curvature.Optical.Flow.Augmented
import Curvature.Optical.Flow.Maximality
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth dependence on a manifold parameter

Corollary 29.17, `st:optical:parameter-flow`, part06.tex lines 3817–3868.
The maximal time interval in one parameter chart equals that for the
augmented autonomous parameter equation. The representative on the
manifold is defined independently of the chosen chart.
-/

open Filter Set Curvature.Parabolic
open scoped Topology ContDiff Manifold

noncomputable section

namespace Curvature.Optical

variable {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace P]
    [ChartedSpace H P] [IsManifold 𝓘(ℝ, H) ∞ P]

local notation "M" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, H)
local notation "S" => ModelWithCorners.prod 𝓘(ℝ) (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, H))
local notation "A" => ModelWithCorners.prod 𝓘(ℝ)
  (ModelWithCorners.prod 𝓘(ℝ) (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, H)))

variable {D : Set (ℝ × E × P)} {V : ℝ × E × P → E}

omit [NormedSpace ℝ E] [ChartedSpace H P] [IsManifold 𝓘(ℝ, H) ∞ P] in
theorem isOpen_parameterSection (hD : IsOpen D) (l : P) : IsOpen (parameterSection D l) :=
  hD.preimage (show Continuous (fun z : ℝ × E => (z.1, z.2, l)) by fun_prop)

omit [NormedSpace ℝ E] [NormedSpace ℝ H] [ChartedSpace H P] [IsManifold 𝓘(ℝ, H) ∞ P] in
theorem isOpen_augmentedDomain (hD : IsOpen D) (e : OpenPartialHomeomorph P H) :
    IsOpen (augmentedDomain D e) := by
  let f : ℝ × E × H → ℝ × E × P := fun z => (z.1, z.2.1, e.symm z.2.2)
  have hc : ContinuousOn f {z | z.2.2 ∈ e.target} :=
    continuousOn_fst.prodMk ((continuous_fst.comp continuous_snd).continuousOn.prodMk
      (e.continuousOn_symm.comp (continuous_snd.comp continuous_snd).continuousOn
        (fun _ hz => hz)))
  exact hc.isOpen_inter_preimage (e.open_target.preimage (continuous_snd.comp continuous_snd)) hD

variable (hD : IsOpen D) (hV : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, H))) 𝓘(ℝ, E) ∞ V D)
include hD hV

omit [IsManifold 𝓘(ℝ, H) ∞ P] in
theorem smooth_parameterField (l : P) :
    ContDiffOn ℝ ∞ (parameterField V l) (parameterSection D l) := by
  refine (isOpen_parameterSection hD l).contDiffOn_iff.mpr fun p hp => ?_
  have h : ContMDiffAt 𝓘(ℝ, ℝ × E) S ∞ (fun z : ℝ × E => (z.1, z.2, l)) p :=
    contDiffAt_fst.contMDiffAt.prodMk
      (contDiffAt_snd.contMDiffAt.prodMk contMDiffAt_const)
  exact ((hV.contMDiffAt (hD.mem_nhds hp)).comp p h).contDiffAt

theorem smooth_augmentedField (l : P) :
    ContDiffOn ℝ ∞ (augmentedField V (chartAt H l)) (augmentedDomain D (chartAt H l)) := by
  let e := chartAt H l
  refine (isOpen_augmentedDomain hD e).contDiffOn_iff.mpr fun p hp => ?_
  have hh : ContMDiffOn J J ∞ e.symm e.target := contMDiffOn_chart_symm
  have hc : ContMDiffAt 𝓘(ℝ, ℝ × E × H) S ∞
      (fun z : ℝ × E × H => (z.1, z.2.1, e.symm z.2.2)) p :=
    contDiffAt_fst.contMDiffAt.prodMk
      ((contDiffAt_fst.comp p contDiffAt_snd).contMDiffAt.prodMk
        ((hh.contMDiffAt (e.open_target.mem_nhds hp.1)).comp p
          (contDiffAt_snd.comp p contDiffAt_snd).contMDiffAt))
  exact ((hV.contMDiffAt (hD.mem_nhds hp.2)).comp p hc).contDiffAt.prodMk contDiffAt_const

variable [FiniteDimensional ℝ E]

omit [IsManifold 𝓘(ℝ, H) ∞ P] in
/-- At fixed parameter the maximal solution contains all closed-interval
solutions through the prescribed point. -/
theorem parameter_maximal_solution {l : P} {s : ℝ} {a : E} (ha : (s, a, l) ∈ D) :
    let T := flowTime (parameterSection D l) (parameterField V l) s a
    IsOpen T ∧ ContDiffOn ℝ ∞ (fun t => parameterFlow D V (t, s, a, l)) T ∧
      MaximalSolution (parameterSection D l) (parameterField V l) s a T
        (fun t => parameterFlow D V (t, s, a, l)) := by
  have ho := isOpen_parameterSection hD l
  have hc := smooth_parameterField hD hV l
  obtain ⟨ht, _, hmax⟩ := maximal_solution ho (spatialRegular_of_smooth ho hc) le_top
    (s := s) (a := a) ha
  exact ⟨ht, hmax.solution.smooth_on_open ht hc, hmax⟩

variable [FiniteDimensional ℝ H]

private theorem parameter_flow_local (z : ℝ × ℝ × E × P) (hz : z ∈ parameterDomain D V) :
    parameterDomain D V ∈ 𝓝 z ∧ ContMDiffAt A M ∞ (parameterFlow D V) z := by
  let e := chartAt H z.2.2.2
  let O := flowDomain (augmentedDomain D e) (augmentedField V e)
  let L : ℝ × ℝ × E × P → ℝ × ℝ × E × H :=
    fun p => (p.1, p.2.1, p.2.2.1, e p.2.2.2)
  have h₀ : z.2.2.2 ∈ e.source := mem_chart_source _ _
  have h₁ := isOpen_augmentedDomain hD e
  have h₂ := smooth_augmentedField hD hV z.2.2.2
  have hopen : IsOpen O := isOpen_flowDomain h₁ (spatialRegular_of_smooth h₁ h₂) le_top
  have hmem : L z ∈ O := by
    change z.1 ∈ flowTime (augmentedDomain D e) (augmentedField V e) z.2.1
      (z.2.2.1, e z.2.2.2)
    rwa [← parameter_time_eq h₀ D V]
  have hid : ContMDiffAt A A ∞ (id : ℝ × ℝ × E × P → ℝ × ℝ × E × P) z := contMDiffAt_id
  have hchart : ContMDiffOn J J ∞ e e.source := contMDiffOn_chart
  have hL : ContMDiffAt A 𝓘(ℝ, ℝ × ℝ × E × H) ∞ L z :=
    hid.fst.prodMk_space (hid.snd.fst.prodMk_space (hid.snd.snd.fst.prodMk_space
      ((hchart.contMDiffAt (e.open_source.mem_nhds h₀)).comp z hid.snd.snd.snd)))
  have hn : ∀ᶠ p in 𝓝 z, p.2.2.2 ∈ e.source ∧ L p ∈ O :=
    (hid.snd.snd.snd.continuousAt.eventually (e.open_source.eventually_mem h₀)).and
      (hL.continuousAt.eventually (hopen.eventually_mem hmem))
  have hs : ∀ᶠ p in 𝓝 z, p.2.2.2 ∈ e.source ∧ p ∈ parameterDomain D V := by
    filter_upwards [hn] with p hp
    refine ⟨hp.1, ?_⟩
    change p.1 ∈ flowTime (parameterSection D p.2.2.2) (parameterField V p.2.2.2)
      p.2.1 p.2.2.1
    rw [parameter_time_eq hp.1 D V]
    exact hp.2
  refine ⟨hs.mono fun _ h => h.2, ?_⟩
  have hc := (smooth_flow h₁ h₂).contDiffAt (hopen.mem_nhds hmem)
  refine ((contDiffAt_fst.comp _ hc).contMDiffAt.comp z hL).congr_of_eventuallyEq ?_
  filter_upwards [hs] with p hp
  exact parameter_flow_eq h₁ h₂ hp.1 (t := p.1) (s := p.2.1) (a := p.2.2.1) hp.2

/-- Smoothness is in all four arguments for a general boundaryless
manifold parameter. No compactness of the parameter space is needed. -/
theorem parameter_flow :
    IsOpen (parameterDomain D V) ∧ ContMDiffOn A M ∞ (parameterFlow D V) (parameterDomain D V) :=
  ⟨isOpen_iff_mem_nhds.mpr fun p hp => (parameter_flow_local hD hV p hp).1,
    fun p hp => (parameter_flow_local hD hV p hp).2.contMDiffWithinAt⟩

end Curvature.Optical
