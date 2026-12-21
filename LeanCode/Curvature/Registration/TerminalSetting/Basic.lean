import Curvature.Registration.MatchedData.Cap
import Curvature.Registration.MatchedData.Slice
import Curvature.Registration.ReferenceExtension
import Curvature.Registration.Setting
import Curvature.Registration.SegmentJet.Basic

/-!
# Translating the clock while retaining the original cap labels

Definition 32.17 (`st:fd034-2:terminal-setting`). The time translation
reuses the physical metric, original normal product and label metric.
The terminal fibre is identified by the point itself. The auxiliary
reference is the identity chart of the ambient extension.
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

theorem capChart_atlas : d.capChart ∈ maximalAtlas S ∞ (Leaf J t d.c) := by
  refine (mem_maximalAtlas_iff_contMDiffOn _).mpr
    ⟨spaceProjection.contDiff.contMDiff.comp_contMDiffOn d.capCoordinates_smooth,?_⟩
  have hm : MapsTo (Einstein.point d.c'.val) (ball (0:X) (p.R₀+p.θ)) d.reference.y.target := by
    intro x hx
    rw [d.zero']
    exact d.reference.contains (p.cap_mem le_rfl (le_of_lt (by simpa using hx)))
  exact d.ψ_inverse.comp (d.reference.atTime_smooth d.c' _ hm)
    (fun x hx => d.atTime_target (le_of_lt (by simpa [capChart] using hx)))

abbrev Extension := ReferenceExtension p.Q d.reference.y.target d.reference.G

def origin (A : d.Extension) : A.V := ⟨0,A.contains p.origin⟩

abbrev model (A : d.Extension) : Reference A.V := A.reference (d.origin A)

abbrev forwardCap := d.physical.shift.index d.c

abbrev TopLeaf :=
  Leaf d.physical.forward.toDomain (d.physical.shift.clock t) d.forwardCap

def original (x : d.TopLeaf) : Leaf J t d.c :=
  ⟨x.val,(d.physical.clock_hit x.val d.c).mp x.property⟩

def translated (x : Leaf J t d.c) : d.TopLeaf :=
  ⟨x.val,(d.physical.clock_hit x.val d.c).mpr x.property⟩

def capEquiv : d.TopLeaf ≃ₜ Leaf J t d.c where
  toFun := d.original
  invFun := d.translated
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

theorem cap_top (hs : p.σ = -1) : d.forwardCap.val = p.upper - p.lower := by
  rw [forwardCap,d.physical.forward_index,d.zero,p.upper_terminal hs]

/-- Exactly the `Setting` of Definition 32.5, for the translated
physical clock and the identity chart on the chosen open extension. -/
abbrev Setup (A : d.Extension) :=
  letI := d.physical.shift.charts (t := t)
  letI := d.physical.shift.manifold (t := t)
  Setting d.physical.translate d.forwardCap (d.model A)

abbrev Field {A : d.Extension} (z : d.Setup A) :=
  letI := d.physical.shift.charts (t := t)
  letI := d.physical.shift.manifold (t := t)
  Registered z

end MatchedData
attribute [local instance] Change.charts Change.manifold

/-- All data for the terminal construction. The initial comparison
is an isometry to the original reference solution only. The registered
field records its coordinates there and continues in the extension. -/
structure TerminalSetting (d : MatchedData p I g J t F γ I' g' J' τ) where
  terminal : p.σ = -1
  extension : d.Extension
  setup : d.Setup extension
  box : setup.Q₁ = p.Q₁
  base : setup.base = d.original ⁻¹' d.K p.R₃
  patch : setup.U = d.original ⁻¹' d.U
  capMap : ∀ x ∈ setup.U, (setup.ψ x).val = d.capCoordinates (d.original x)
  registered : d.Field setup
  W : Set M
  Φ : M → M'
  isometry : IsometryOn I I' g g' W Φ
  neighborhood : ∀ q ∈ d.K p.R, q.val ∈ W
  image : MapsTo Φ W d.reference.y.source
  future : ∀ x ∈ W, ∀ v, d.physical.orientation.future x v →
    d.reference.orientation.future (Φ x) (mfderiv I I' Φ x v)
  coordinates : ∀ x ∈ W, registered.Y x = d.reference.y.toFun (Φ x)
  cap : ∀ q : Leaf J t d.c, q.val ∈ W →
    q ∈ d.ψ.source ∧ Φ q.val = (d.ψ q).val ∧
      mfderiv I I' Φ q.val (normal I g t q.val) = normal I' g' τ (Φ q.val)

namespace TerminalSetting

variable {d} (A : TerminalSetting d)

abbrev Y := A.registered.Y
abbrev ref := d.model A.extension
def Fc := Registration.coordinates t A.Y

theorem metric_past :
    EqOn A.ref.G d.reference.G ((A.extension.V : Set Target) ∩ {y | y 0 ≤ 0}) :=
  A.extension.reference_past _

end TerminalSetting
end Curvature.Registration
