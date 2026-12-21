import Curvature.Registration.TerminalSetting
import Curvature.Registration.GraphMetric

/-!
# Relative inverses of sections of the clock projection

For st:fd034-2:branch-local the inverse chart is taken with the
original clock. No endpoint is removed. Working on a relatively
open parameter domain also allows the final closed collar.
-/

open Filter Module Set Metric Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "A₄" => 𝓘(ℝ,Model)

variable {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    {g' : BilinearField I' M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    (d : MatchedData p I g J t F γ I' g' J' τ)

namespace TerminalSetting
attribute [local instance] Change.charts Change.manifold

variable {d} (A : TerminalSetting d)

variable {D : Set Model} {P : Model → M} {η : Model → ℝ} {z : Model}

theorem unique_parameters (hsec : SectionOn t A.Y P η D)
    (hD : ∀ w ∈ D, D ∈ 𝓝[J.carrier ×ˢ (univ : Set X)] w) :
    UniqueDiffOn ℝ D := by
  intro w hw
  have hs : D ⊆ Icc p.lower p.upper ×ˢ (univ : Set X) := by
    intro x hx
    refine ⟨?_,mem_univ _⟩
    rw [← hsec.time x hx,← d.physical.interval]
    exact d.physical.space.slab.values _
  apply GraphMetric.unique d.physical.lt (hs hw).1 _ hs
  rw [← d.physical.interval]
  exact hD w hw

theorem inverse_of_section (hsec : SectionOn t A.Y P η D) (hz : z ∈ D)
    (hr : R1At I g t A.Y A.ref.G A.ref.ν A.setup.U₁ (P z)) :
    ∃ c : Temporal.ClockChart I J t (P z), ⇑c.e = A.Fc ∧ P =ᶠ[𝓝[D] z] c.e.symm := by
  have hi := d.physical.coordinates_invertible A.registered.solution.smooth A.setup.axis hr
  obtain ⟨c,hc⟩ := d.physical.clock_inverse d.smooth
    (spatial_extensions A.registered.solution.extensions) hi
  refine ⟨c,hc,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (hsec.continuous z hz).preimage_mem_nhdsWithin
      (c.open_source.mem_nhds c.mem)] with w hw hm
  have h : c.e (P w) = w := (congrFun hc _).trans (hsec.left w hw)
  exact (c.e.left_inv (show P w ∈ c.e.source from hm)).symm.trans (congrArg c.e.symm h)

theorem section_smooth (hsec : SectionOn t A.Y P η D) (hz : z ∈ D)
    (hr : R1At I g t A.Y A.ref.G A.ref.ν A.setup.U₁ (P z)) :
    ContMDiffWithinAt A₄ I ∞ P D z := by
  obtain ⟨c,hc,he⟩ := A.inverse_of_section hsec hz hr
  have hz' : c.e (P z) = z := (congrFun hc _).trans (hsec.left z hz)
  have ht := c.e.map_source c.mem
  rw [hz'] at ht
  apply ContMDiffWithinAt.congr_of_eventuallyEq_of_mem _ he hz
  apply (c.inverse_smooth z ht).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,(hsec.continuous z hz).preimage_mem_nhdsWithin
    (c.open_source.mem_nhds c.mem)] with w hw hm
  have H := c.e.map_source (show P w ∈ c.e.source from hm)
  rwa [show c.e (P w) = w from (congrFun hc _).trans (hsec.left w hw)] at H

theorem section_open (hsec : SectionOn t A.Y P η D)
    (hD : ∀ w ∈ D, D ∈ 𝓝[J.carrier ×ˢ (univ : Set X)] w)
    (hr : ∀ w ∈ D, R1At I g t A.Y A.ref.G A.ref.ν A.setup.U₁ (P w)) :
    IsOpen (P '' D) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨c,hc,he⟩ := A.inverse_of_section hsec hw (hr w hw)
  have hz' : c.e (P w) = w := (congrFun hc _).trans (hsec.left w hw)
  have hc' : Tendsto c.e (𝓝 (P w)) (𝓝 w) := by
    have H := (c.smooth c.mem).continuousAt.tendsto
    rwa [hz'] at H
  have ht : Tendsto c.e (𝓝 (P w)) (𝓝[J.carrier ×ˢ (univ : Set X)] w) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hc',?_⟩
    filter_upwards [c.open_source.mem_nhds c.mem] with x hx
    exact ⟨(c.time x hx).symm ▸ d.physical.space.slab.values x,mem_univ _⟩
  have h' : Tendsto c.e (𝓝 (P w)) (𝓝[D] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc',ht (hD w hw)⟩
  filter_upwards [c.open_source.mem_nhds c.mem,h'.eventually he,
    h'.eventually self_mem_nhdsWithin] with x hx hxe hxd
  exact ⟨c.e x,hxd,hxe.trans (c.e.left_inv hx)⟩

/-- An open representative of all four components, including at a
parameter whose physical time is an endpoint. -/
theorem section_Y_germ (hsec : SectionOn t A.Y P η D) (hz : z ∈ D)
    (hr : R1At I g t A.Y A.ref.G A.ref.ν A.setup.U₁ (P z)) :
    Coarea.ExtendsAt ∞ D z (A.Y ∘ P) := by
  obtain ⟨c,hc,_⟩ := A.inverse_of_section hsec hz hr
  have ha := mem_extChartAt_source (I := I) (P z)
  obtain ⟨ψ,U,ho,hm,hψ,hu⟩ := c.inverse (P z) c.mem (P z) ha
  obtain ⟨f,V,R⟩ := A.registered.solution.extensions (P z) (P z) (A.Y (P z))
    ha (mem_extChartAt_source _)
  have hU : IsOpen (U ∩ ψ ⁻¹' V) :=
    hψ.continuousOn.isOpen_inter_preimage ho R.isOpen
  have hmem : z ∈ U ∩ ψ ⁻¹' V := by
    have H := (hu _ (c.e.map_source c.mem) hm).2
    rw [c.e.left_inv c.mem] at H
    rw [show z = c.e (P z) from ((congrFun hc _).trans (hsec.left z hz)).symm]
    exact ⟨hm,show ψ (c.e (P z)) ∈ V from H.symm ▸ R.mem⟩
  have hne := (hsec.continuous z hz).preimage_mem_nhdsWithin
    (c.open_source.mem_nhds c.mem)
  obtain ⟨W,hw,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hne
  obtain ⟨O,hO,ho',hm'⟩ := _root_.mem_nhds_iff.mp hw
  refine ⟨f ∘ ψ,(U ∩ ψ ⁻¹' V) ∩ O,hU.inter ho',⟨hmem,hm'⟩,R.smooth.comp
    (hψ.mono (fun _ hw => hw.1.1)) (fun _ hw => hw.1.2),?_⟩
  rintro w ⟨hw,⟨hwU,hwV⟩,hwO⟩
  have hs : P w ∈ c.e.source := hsub ⟨hO hwO,hw⟩
  have he : c.e (P w) = w := (congrFun hc _).trans (hsec.left w hw)
  have he' : c.e.symm w = P w := (congrArg c.e.symm he.symm).trans (c.e.left_inv hs)
  obtain ⟨ha',he''⟩ := hu w (he ▸ c.e.map_source hs) hwU
  rw [he'] at ha' he''
  have hv : extChartAt I (P z) (P w) ∈ V := he'' ▸ (show ψ w ∈ V from hwV)
  rw [Function.comp_apply,he'',R.agrees _ ha' hv,extChartAt_model_space_eq_id]
  rfl

theorem section_height_germ (hsec : SectionOn t A.Y P η D) (hz : z ∈ D)
    (hr : R1At I g t A.Y A.ref.G A.ref.ν A.setup.U₁ (P z)) :
    Coarea.ExtendsAt ∞ D z η := by
  obtain ⟨ψ,U,ho,hm,hψ,he⟩ := A.section_Y_germ hsec hz hr
  let L : Target →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine ⟨L ∘ ψ,U,ho,hm,L.contDiff.comp_contDiffOn hψ,?_⟩
  intro w hw
  rw [Function.comp_apply,he hw,Function.comp_apply,hsec.value w hw.1]
  rfl

end TerminalSetting
end Curvature.Registration
