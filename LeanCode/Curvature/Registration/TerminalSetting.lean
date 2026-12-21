import Curvature.Registration.TerminalSetting.Basic

/-!
# A working terminal branch

Definition 32.17 (`st:fd034-2:terminal-setting`). Keep P and the
height in the original time. Their evaluations after the affine shift
are a registered graph with the prescribed radii. The branch boost
always uses the observer of the same ambient extension.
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

variable {d} (A : TerminalSetting d)

/-- Register a map in the forward clock without changing spatial data. -/
def shift (p : CapParameters) {Z : Type*} (f : Model → Z) (z : Model) :=
  f (z.1 + p.lower,z.2)

structure Branch (A : TerminalSetting d) (a : ℝ) where
  start : a ∈ Ico p.b₀ 0
  P : Model → M
  h : Model → ℝ
  graph : Graph I g (d.physical.shift.clock t) A.Y A.ref.G A.ref.ν A.setup.U₁
    (a - p.lower) (p.upper - p.lower) (radius p.R p.Cb (p.upper - p.lower))
    (shift p P) (shift p h)
  cap : ∀ x : X, ‖x‖ < p.R → P (0,x) = (d.capInverse x).val
  boost : ∀ z ∈ p.E a, tilt I g t A.Y A.ref.G A.ref.ν (P z) ≤ 5/4
  height : ∀ z ∈ p.E a, h z ∈ Icc (-(1/2)) 0

namespace Branch
variable {A} {a : ℝ} (B : Branch A a)

def slice (s : ℝ) := B.P '' ({s} ×ˢ ball (0:X) (p.r s))

include A in
theorem radius_eq (s : ℝ) :
    radius p.R p.Cb (p.upper-p.lower) (s-p.lower) = p.r s := by
  rw [radius,p.upper_terminal A.terminal,CapParameters.r]
  ring

include A in
theorem domain_iff (z : Model) :
    (z.1-p.lower,z.2) ∈ graphDomain (a-p.lower) (p.upper-p.lower)
      (radius p.R p.Cb (p.upper-p.lower)) ↔ z ∈ p.E a := by
  simp only [graphDomain,CapParameters.E,mem_setOf_eq,mem_Ioc,sub_lt_sub_iff_right,
    sub_le_sub_iff_right]
  rw [radius_eq (A := A),p.upper_terminal A.terminal]

theorem time {z : Model} (hz : z ∈ p.E a) : t (B.P z) = z.1 := by
  have he := B.graph.time _ ((domain_iff (A := A) (a := a) z).mpr hz)
  simp only [shift,sub_add_cancel,Prod.mk.eta,d.physical.shift_clock_apply,
    sub_left_inj] at he
  exact he

theorem value {z : Model} (hz : z ∈ p.E a) : A.Y (B.P z) = Einstein.point (B.h z) z.2 := by
  have he := B.graph.value _ ((domain_iff (A := A) (a := a) z).mpr hz)
  simpa only [shift,sub_add_cancel,Prod.mk.eta] using he

theorem inverse {z : Model} (hz : z ∈ p.E a) : A.Fc (B.P z) = z := by
  rw [Fc,Registration.coordinates,Registration.spatial,B.time hz,B.value hz,Einstein.spacePart_point]

theorem in_box {z : Model} (hz : z ∈ p.E a) : A.Y (B.P z) ∈ p.Q₁ := by
  have ht : z.1 ∈ Icc p.b₀ 0 := ⟨B.start.1.trans hz.1.1.le,hz.1.2⟩
  rw [B.value hz]
  exact CapParameters.mem_box.mpr
    ⟨B.height _ hz,hz.2.le.trans ((p.radius_bounds ht).2.trans p.R_lt.le)⟩

theorem agrees {z : Model} (hz : z ∈ p.E a) :
    A.Y (B.P z) ∈ d.reference.y.target ∧
      A.ref.G (A.Y (B.P z)) = d.reference.G (A.Y (B.P z)) := by
  have hm := A.extension.contains (p.Q₁_subset A.terminal (B.in_box hz))
  have ht : A.Y (B.P z) 0 ≤ 0 := (B.in_box hz).1.2
  exact ⟨A.extension.domain ⟨hm,ht⟩,A.metric_past ⟨hm,ht⟩⟩

end Branch
end TerminalSetting
end Curvature.Registration
