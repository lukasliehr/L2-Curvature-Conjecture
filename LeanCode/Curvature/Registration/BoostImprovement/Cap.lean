import Curvature.Registration.TerminalSetting
import Curvature.Registration.BoostImprovement.Cylinder
import Curvature.Registration.BoostDerivatives.Matched

/-!
# Top values and the original reference map

On the open comparison neighbourhood the original immersion agrees
with the inverse reference coordinates. Thus the original normals
agree on the cap, even at points where differentiating just the
restriction to the cap would lose the time component.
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

namespace TerminalSetting.Branch
attribute [local instance] Change.charts Change.manifold
open BoostImprovement
local notation "D" => 𝓘(ℝ,Model)
variable {d} {A : TerminalSetting d} {a : ℝ} (B : Branch A a)


def excess (z : Model) :=
  Boost.value I I' g g' t τ (d.reference.y.invFun ∘ A.Y) (B.P z) - 1

theorem height_zero (z : Model) (hz : z ∈ p.E a) (ht : z.1 = 0) : B.h z = 0 := by
  obtain ⟨s,x⟩ := z
  change s = 0 at ht
  subst s
  have hx : ‖x‖ < p.R := by simpa [CapParameters.r] using hz.2
  have hh := B.graph.terminal x (by simpa [radius] using hx)
  simpa only [shift,p.upper_terminal A.terminal,sub_add_cancel] using hh

theorem cap_agreement {q : M} (hq : q ∈ A.W) :
    d.reference.y.invFun ∘ A.Y =ᶠ[𝓝 q] A.Φ := by
  filter_upwards [A.isometry.openSet.mem_nhds hq] with y hy
  rw [TerminalSetting.Y,Function.comp_apply,A.coordinates _ hy,d.reference.y.left_inv' (A.image hy)]

theorem excess_zero (z : Model) (hz : z ∈ p.E a) (ht : z.1 = 0) : B.excess z = 0 := by
  obtain ⟨s,x⟩ := z
  change s = 0 at ht
  subst s
  have hx : ‖x‖ < p.R := by simpa [CapParameters.r] using hz.2
  have hm := A.neighborhood _ (d.capInverse_mem
    (p.R_lt.trans (p.R₂_lt.trans p.R₃_lt)).le hx.le)
  have he := cap_agreement hm
  rw [excess,B.cap x hx,Boost.value,he.mfderiv_eq,he.self_of_nhds,
    (A.cap _ hm).2.2,normal_unit (d.reference.timelike _)]
  norm_num

end TerminalSetting.Branch
end Curvature.Registration
