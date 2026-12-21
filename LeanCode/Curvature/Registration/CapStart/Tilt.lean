import Curvature.Registration.Identification
import Curvature.Registration.Graph.Differential

/-!
# Tilt near the terminal patch

Part 6, `st:fm034-2:cap-start`. Isometry gives invertibility of the
differential without any assumption of injectivity on a whole domain.
The pushed normal is continuous up to the cap by the full chart germ.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion Model ClockChart)
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "A₄" => 𝓘(ℝ,Model)


variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Y Z : M → Einstein.X} {G : Einstein.X → Chart.Form Einstein.X}
    {ν : Einstein.X → Einstein.X} {U₁ V : Set Einstein.X} {W K : Set M}
    (P : Physical I g J t F 0 T γ)

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] in
theorem Identification.SmoothAt.differentiable {p : M} (h : Identification.SmoothAt I Z p) :
    MDifferentiableAt I D₄ Z p := by
  obtain ⟨φ,U,D⟩ := h
  have hp := mem_extChartAt_source (I := I) p
  have hd := ((D.smooth.contDiffAt (D.isOpen.mem_nhds D.mem)).differentiableAt
    (by simp)).mdifferentiableAt
  have hc : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I p) p :=
    mdifferentiableAt_extChartAt (mem_chart_source H _)
  apply (hd.comp p hc).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds' hp,
    (continuousAt_extChartAt' hp).preimage_mem_nhds (D.isOpen.mem_nhds D.mem)] with z hz hu
  exact (Identification.chart_value D hz hu).symm

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [IsManifold I ∞ M] in
theorem R1.congr {O : Set M} (h : R1 I g t Z G ν U₁ W)
    (ho : IsOpen O) (hs : O ⊆ W) (he : EqOn Y Z O) : R1 I g t Y G ν U₁ O := by
  refine ⟨ho,fun p hp => ?_⟩
  have hz := h.atPoint p (hs hp)
  have heq : mvfderiv I Y p = mvfderiv I Z p := by
    exact (he.eventuallyEq_of_mem (ho.mem_nhds hp)).mfderiv_eq (I := I) (I' := D₄)
  constructor
  · rw [he hp]
    exact hz.mem
  · rw [heq]
    exact hz.invertible
  · rw [heq,he hp]
    exact hz.metric
  · rw [heq,he hp]
    exact hz.future

namespace Physical

include P

theorem registration_of_isometry (ho : IsOpen W) (hm : MapsTo Z W U₁)
    (hi : ∀ p ∈ W, ∀ v w, g p v w = G (Z p) (mvfderiv I Z p v) (mvfderiv I Z p w))
    (hf : ∀ p ∈ W, ∀ v, P.orientation.future p v → G (Z p) (ν (Z p)) (mvfderiv I Z p v) < 0) :
    R1 I g t Z G ν U₁ W := by
  refine ⟨ho,fun p hp => ⟨hm hp,?_,hi p hp,fun v hv => ?_⟩⟩
  · let L := mvfderiv I Z p
    have hu : Function.Injective L := by
      intro v w he
      apply P.space.slab.metric.nondegenerate p
      ext z
      rw [hi p hp,hi p hp,show mvfderiv I Z p v = _ from he]
    letI := tangent_finite I p
    letI : T2Space (TangentSpace I p) := inferInstanceAs (T2Space E)
    have he : finrank ℝ (TangentSpace I p) = finrank ℝ Einstein.X := by
      simp [tangent_finrank,P.space.slab.dimension,Einstein.X]
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) he).mp hu
    exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hu,hs⟩).toContinuousLinearEquiv,rfl⟩
  · exact ⟨by rw [← hi p hp]; exact hv.1,hf p hp v ((P.future_iff p v).mpr hv)⟩

theorem pushed_normal_continuous {p : M} (h : Identification.SmoothAt I Z p) :
    ContinuousAt (pushedNormal I g t Z) p := by
  obtain ⟨φ,U,D⟩ := h
  have hp := mem_extChartAt_source (I := I) p
  have hφ := (D.smooth.continuousOn_fderiv_of_isOpen D.isOpen (by simp)).continuousAt
    (D.isOpen.mem_nhds D.mem)
  have hc := (P.space.slab.normal_continuous p).continuousAt (extChartAt_source_mem_nhds' hp)
  apply ((hφ.comp (continuousAt_extChartAt' hp)).clm_apply hc).congr
  filter_upwards [extChartAt_source_mem_nhds' hp,
    (continuousAt_extChartAt' hp).preimage_mem_nhds (D.isOpen.mem_nhds D.mem)] with z hz hu
  exact Identification.chart_deriv D hz hu _

theorem tilt_continuous (hG : ContinuousOn G V) (hV : U₁ ⊆ V) (hν : ContinuousOn ν U₁)
    (hz : ∀ p ∈ W, Identification.SmoothAt I Z p) (hm : MapsTo Z W U₁) :
    ContinuousOn (tilt I g t Z G ν) W := by
  have hc : ContinuousOn Z W := fun p hp => (hz p hp).differentiable.continuousAt.continuousWithinAt
  have hn : ContinuousOn (pushedNormal I g t Z) W :=
    fun p hp => (P.pushed_normal_continuous (hz p hp)).continuousWithinAt
  exact (((hG.comp hc (hm.mono_right hV)).clm_apply hn).clm_apply (hν.comp hc hm)).neg

end Physical

end Curvature.Registration
