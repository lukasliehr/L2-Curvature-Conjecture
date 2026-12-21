import Curvature.Registration.TerminalInfimum.Closed
import Curvature.Registration.BranchLocal

/-!
# The relative inverse, including the initial cut

For `st:fd034-2:terminal-infimum`, the length restriction makes the
bottom of the extended branch the actual lower face. The section
therefore has open image. The time orientation and both smooth
clock charts are those of the original physical and reference slabs.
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

namespace TerminalSetting

attribute [local instance] Change.charts Change.manifold

variable {d} {A : TerminalSetting d} {a b : ℝ} {z : Model}

namespace ClosedBranch

variable (B : ClosedBranch A)

theorem atPoint (hz : z ∈ p.Eplus p.b₀) :
    R1At I g t A.Y A.ref.G A.ref.ν A.setup.U₁ (B.P z) := by
  obtain ⟨_,hw,hm⟩ := B.registration
  exact hw.atPoint _ (hm hz)

theorem local_graph : A.LocalGraph B.P B.h (p.Eplus p.b₀) := by
  obtain ⟨U,hu,he⟩ := B.relative
  refine A.local_graph B.sectionOn (fun z hz => ?_) (fun _ => B.atPoint) B.image
  rw [he] at hz ⊢
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hz.1)) self_mem_nhdsWithin

theorem registration_image : R1 I g t A.Y A.ref.G A.ref.ν A.setup.U₁ (B.P '' p.Eplus p.b₀) := by
  refine ⟨B.local_graph.open_image,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact B.atPoint hz

theorem geometry (hz : z ∈ p.Eplus p.b₀) :
    GraphMetric.Estimates d B.P B.h A.comparison (p.Eplus p.b₀) z :=
  B.local_graph.geometry hz ((B.tilt hz).2.trans ((B.margin z hz).2.1.trans (by norm_num)))

theorem cap_in_W (q : Leaf J t d.c) (hq : q.val ∈ B.P '' p.Eplus p.b₀) : q.val ∈ A.W := by
  obtain ⟨⟨s,x⟩,hs,he⟩ := hq
  have ht : s = 0 := (B.time hs).symm.trans ((congrArg t he).trans (q.property.trans d.zero))
  subst s
  have hx : ‖x‖ < p.R := by simpa [CapParameters.r] using hs.2
  rw [B.cap x hx] at he
  rw [← he]
  exact A.neighborhood _ (d.capInverse_mem (p.R_lt.trans (p.R₂_lt.trans p.R₃_lt)).le hx.le)

theorem comparison_cap (q : Leaf J t d.c) (hq : q.val ∈ B.P '' p.Eplus p.b₀) :
    q ∈ d.ψ.source ∧ A.comparison q.val = (d.ψ q).val ∧
    mfderiv I I' A.comparison q.val (normal I g t q.val) = normal I' g' τ (A.comparison q.val) := by
  have hm := B.cap_in_W q hq
  have he : A.comparison =ᶠ[𝓝 q.val] A.Φ := by
    filter_upwards [A.isometry.openSet.eventually_mem hm] with y hy
    rw [comparison,Function.comp_apply,Y,A.coordinates y hy,d.reference.y.left_inv' (A.image hy)]
  obtain ⟨hψ,hq',hv⟩ := A.cap q hm
  refine ⟨hψ,he.eq_of_nhds.trans hq',?_⟩
  rw [he.mfderiv_eq (I := I) (I' := I'),he.eq_of_nhds]
  exact hv

end ClosedBranch
end TerminalSetting
end Curvature.Registration
