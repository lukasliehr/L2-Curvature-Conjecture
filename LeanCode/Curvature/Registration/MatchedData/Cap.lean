import Curvature.Registration.MatchedData
import Curvature.Registration.MatchedData.Points

/-!
# The open cap patch and its compact subsets

Definitions 32.15 and 32.17 (`st:fm034-2:matched-data`,
`st:fd034-2:terminal-setting`). The inverse cap label is formed in
the original reference coordinates and mapped back by ψ. The compact
sets are taken in the original physical zero leaf.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

namespace MatchedData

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

def capInverse (x : X) : Leaf J t d.c := d.ψ.symm (d.reference.atTime d.c' x)

def capSpace (q : Leaf J t d.c) := Einstein.spacePart (d.capCoordinates q)

theorem atTime_cap {x : X} (hx : ‖x‖ ≤ p.R₀+p.θ) :
    (d.reference.atTime d.c' x).val = d.reference.y.invFun (Einstein.point 0 x) := by
  have he : Einstein.point d.c'.val x ∈ d.reference.y.target := by
    rw [d.zero']
    exact d.reference.contains (p.cap_mem le_rfl hx)
  rw [d.reference.atTime_apply d.c' he,d.zero']

theorem atTime_target {x : X} (hx : ‖x‖ ≤ p.R₀+p.θ) :
    d.reference.atTime d.c' x ∈ d.ψ.target := by
  obtain ⟨q,hq,he⟩ := d.covers x (by simpa using hx)
  rw [show d.reference.atTime d.c' x = q from Subtype.ext ((d.atTime_cap hx).trans he.symm)]
  exact hq

theorem capInverse_spec {x : X} (hx : ‖x‖ ≤ p.R₀+p.θ) :
    d.capInverse x ∈ d.ψ.source ∧ (d.ψ (d.capInverse x)).val ∈ d.reference.y.source ∧
      d.capCoordinates (d.capInverse x) = Einstein.point 0 x := by
  have ha := d.atTime_target hx
  have hm := d.reference.contains (p.cap_mem le_rfl hx)
  refine ⟨d.ψ.map_target ha,?_,?_⟩
  · rw [capInverse,d.ψ.right_inv ha,d.atTime_cap hx]
    exact d.reference.y.map_target' hm
  · rw [capCoordinates,capInverse,d.ψ.right_inv ha,d.atTime_cap hx,d.reference.y.right_inv' hm]

theorem capSpace_inverse {x : X} (hx : ‖x‖ ≤ p.R₀+p.θ) : d.capSpace (d.capInverse x) = x := by
  rw [capSpace,(d.capInverse_spec hx).2.2,Einstein.spacePart_point]

theorem capInverse_mem {r : ℝ} (hr : r ≤ p.R₀+p.θ) {x : X} (hx : ‖x‖ ≤ r) :
    d.capInverse x ∈ d.K r :=
  ⟨(d.capInverse_spec (hx.trans hr)).1,(d.capInverse_spec (hx.trans hr)).2.1,
    by change ‖d.capSpace _‖ ≤ _; rwa [d.capSpace_inverse (hx.trans hr)]⟩

theorem capInverse_left {r : ℝ} (hr : r ≤ p.R₀+p.θ) {q : Leaf J t d.c} (hq : q ∈ d.K r) :
    d.capInverse (d.capSpace q) = q := by
  have h : ‖d.capSpace q‖ ≤ r := hq.2.2
  apply d.cap_injective (d.capInverse_mem hr h) hq
  rw [(d.capInverse_spec (h.trans hr)).2.2,capSpace,← d.cap_time hq.2.1,Einstein.point_spacePart]

theorem capInverse_continuous : ContinuousOn d.capInverse (closedBall 0 (p.R₀+p.θ)) := by
  refine d.ψ.continuousOn_symm.comp (d.reference.atTime_continuous d.c' ?_) ?_
  · intro x hx
    rw [d.zero']
    exact d.reference.contains (p.cap_mem le_rfl (by simpa using hx))
  · exact fun _ hx => d.atTime_target (by simpa using hx)

theorem K_eq {r : ℝ} (hr : r ≤ p.R₀+p.θ) :
    d.K r = d.capInverse '' closedBall (0:X) r := by
  ext q
  exact ⟨fun hq => ⟨d.capSpace q,by simpa [capSpace] using hq.2.2,
    d.capInverse_left hr hq⟩,by
    rintro ⟨x,hx,rfl⟩
    exact d.capInverse_mem hr (by simpa using hx)⟩

theorem K_compact {r : ℝ} (hr : r ≤ p.R₀+p.θ) : IsCompact (d.K r) := by
  rw [d.K_eq hr]
  exact (isCompact_closedBall _ _).image_of_continuousOn
    (d.capInverse_continuous.mono (closedBall_subset_closedBall hr))

theorem U_open : IsOpen d.U := by
  let V := d.ψ.source ∩ (fun q => (d.ψ q).val) ⁻¹' d.reference.y.source
  have hψ := continuous_subtype_val.comp_continuousOn d.ψ.continuousOn
  have hv : IsOpen V := hψ.isOpen_inter_preimage d.ψ.open_source d.reference.source_open
  have hy : ContinuousOn d.capCoordinates V := d.reference.smooth.continuousOn.comp
    (hψ.mono inter_subset_left) inter_subset_right
  have he : d.U = V ∩ d.capSpace ⁻¹' ball 0 (p.R₀+p.θ) := by
    ext x
    simp [V,U,capSpace,and_assoc]
    exact fun h _ _ => h
  rw [he]
  exact (spaceProjection.continuous.comp_continuousOn hy).isOpen_inter_preimage hv isOpen_ball

/-- On the open cap patch the original spatial label map is a chart
onto the entire open ball. -/
def capChart : OpenPartialHomeomorph (Leaf J t d.c) X where
  source := d.U
  target := ball 0 (p.R₀+p.θ)
  toFun := d.capSpace
  invFun := d.capInverse
  open_source := d.U_open
  open_target := isOpen_ball
  map_source' _ hx := by simpa [capSpace] using hx.2.2
  map_target' x hx := by
    have hh : ‖x‖ < p.R₀+p.θ := by simpa using hx
    have h := d.capInverse_spec hh.le
    exact ⟨h.1,h.2.1,by change ‖d.capSpace _‖ < _; rwa [d.capSpace_inverse hh.le]⟩
  left_inv' _ hx := d.capInverse_left le_rfl ⟨hx.1,hx.2.1,hx.2.2.le⟩
  right_inv' _ hx := d.capSpace_inverse (le_of_lt (by simpa using hx))
  continuousOn_toFun := spaceProjection.continuous.comp_continuousOn
    (d.reference.smooth.continuousOn.comp
      ((continuous_subtype_val.comp_continuousOn d.ψ.continuousOn).mono fun _ hx => hx.1)
      (fun _ hx => hx.2.1))
  continuousOn_invFun := d.capInverse_continuous.mono ball_subset_closedBall

theorem capCoordinates_smooth : ContMDiffOn S D₄ ∞ d.capCoordinates d.U :=
  d.reference.smooth.comp
    ((d.reference.leaf d.c').comp_contMDiffOn (d.ψ_smooth.mono (fun _ hx => hx.1)))
    (fun _ hx => hx.2.1)

end MatchedData
end Curvature.Registration
