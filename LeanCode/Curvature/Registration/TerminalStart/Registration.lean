import Curvature.Registration.TerminalStart.Match
import Curvature.Registration.TerminalStart.Forms
import Curvature.Registration.CapStart

/-!
# Registration of the initial geometric isometry

For st:fd034-2:terminal-start the original map and both normals are
compared in the common chart. Restrict its range to the open cutoff
region, retaining the entire closed coordinate cap of radius R₂.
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

namespace MatchedData
attribute [local instance] Change.charts Change.manifold

theorem K_interior {r s : ℝ} (hrs : r < s) (hs : s < p.R₀+p.θ) :
    d.K r ⊆ interior (d.K s) := by
  let V := {z : Target | ‖Einstein.spacePart z‖ < s}
  have ho : IsOpen V := isOpen_lt spaceProjection.continuous.norm continuous_const
  have hh := d.capCoordinates_smooth.continuousOn.isOpen_inter_preimage d.U_open ho
  exact fun q hq => interior_maximal
    (show d.U ∩ d.capCoordinates ⁻¹' V ⊆ d.K s from fun x hx =>
      ⟨hx.1.1,hx.1.2.1,(show ‖Einstein.spacePart (d.capCoordinates x)‖ < s from hx.2).le⟩)
    hh ⟨d.K_subset_U (hrs.trans hs) hq,hq.2.2.trans_lt hrs⟩

namespace InitialMatch
variable {d} (m : d.InitialMatch) {L : d.Extension} (Z : d.Setup L) {x : M}

abbrev Y := d.reference.y.toFun ∘ m.Φ

def region := m.W ∩ m.Y ⁻¹' Z.U₁

theorem smoothAt (hx : x ∈ m.W) : Identification.SmoothAt I m.Y x := by
  have ha := mem_extChartAt_source (I := I) x
  have hb := mem_extChartAt_source (I := I') (m.Φ x)
  obtain ⟨_,_,A⟩ := m.isometry.extensions x hx x (m.Φ x) ha hb
  obtain ⟨_,_,B⟩ := d.reference.forward _ (m.image hx) _ hb
  exact ⟨_,_,B.comp A ha⟩

theorem derivative (hx : x ∈ m.W) (v : TangentSpace I x) :
    mvfderiv I m.Y x v = mvfderiv I' d.reference.y.toFun (m.Φ x) (mfderiv I I' m.Φ x v) :=
  mfderiv_comp_apply _ ((d.reference.smooth.contMDiffAt
    (d.reference.source_open.mem_nhds (m.image hx))).mdifferentiableAt (by simp))
    (m.isometry.differentiable hx) v

theorem region_open : IsOpen (m.region Z) :=
  (d.reference.smooth.continuousOn.comp m.isometry.smooth.continuousOn m.image
    ).isOpen_inter_preimage m.isometry.openSet Z.open₁

theorem model_mem (hx : x ∈ m.region Z) : d.reference.y.toFun (m.Φ x) ∈ L.V := by
  have h : m.Y x ∈ (d.model L).V := Z.subV hx.2
  rw [model,L.reference_target] at h
  exact h

theorem registration (hs : p.σ = -1) :
    R1 I g (d.physical.shift.clock t) m.Y (d.model L).G (d.model L).ν Z.U₁ (m.region Z) := by
  refine d.physical.translate.registration_of_isometry (m.region_open Z) (fun _ hx => hx.2)
    ?_ ?_
  · intro x hx v w
    have hh := m.image hx.1
    have ht := d.reference_nonpositive hs (d.reference.y.map_source' hh)
    rw [m.derivative hx.1,m.derivative hx.1]
    exact (m.isometry.metric x hx.1 v w).trans (d.model_metric L hh (m.model_mem Z hx) ht _ _).symm
  · intro x hx v hv
    have hh := m.image hx.1
    have ht := d.reference_nonpositive hs (d.reference.y.map_source' hh)
    have hu := m.future x hx.1 v ((d.translated_future _ _).mp hv)
    have hF := (d.model_future L hh (m.model_mem Z hx) ht _).mpr hu
    have hn : m.Y x ∈ (d.model L).V := Z.subV hx.2
    rw [m.derivative hx.1,(d.model L).isMetricOn.symm _ hn]
    exact (((d.model L).future_iff hn _).mp hF).2

theorem cap_mem (hbox : Z.Q₁ = p.Q₁) (q : Leaf J t d.c) (hq : q ∈ d.K p.R₂) :
    q.val ∈ m.region Z := by
  have hh := m.neighborhood q hq
  refine ⟨hh,Z.inner ?_⟩
  rw [hbox,Y,Function.comp_apply,(m.cap q hh).2.1]
  change d.capCoordinates q ∈ p.Q₁
  refine ⟨?_,hq.2.2⟩
  rw [d.cap_time hq.2.1]
  exact ⟨by norm_num,le_rfl⟩

theorem cap_normal (hs : p.σ = -1) (q : d.TopLeaf) (hq : q.val ∈ m.region Z) :
    pushedNormal I g (d.physical.shift.clock t) m.Y q.val = (d.model L).ν (m.Y q.val) := by
  have hh := m.image hq.1
  have ht := d.reference_nonpositive hs (d.reference.y.map_source' hh)
  have he : normal I g (d.physical.shift.clock t) q.val = normal I g t q.val :=
    (d.physical.translate_clock _).2.2.2
  have hn : mfderiv I I' m.Φ q.val (normal I g t q.val) = normal I' g' τ (m.Φ q.val) :=
    (m.cap (d.original q) hq.1).2.2
  rw [pushedNormal,m.derivative hq.1,he,hn]
  exact d.model_normal L hh (m.model_mem Z hq) ht

end InitialMatch
end MatchedData
end Curvature.Registration
