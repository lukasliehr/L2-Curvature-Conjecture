import Curvature.Registration.TerminalStart.Inverse

/-!
# Restricting the uniform inverse to the first shrinking ball

The affine time change is undone only after restricting the clock
chart to a graph with a common time width. All endpoint statements
use the original terminal fibre and its inverse labels.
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

theorem first_branch (hr : R1 I g (d.physical.shift.clock t) A.Y
    A.ref.G A.ref.ν A.setup.U₁ A.W) : ∃ a : ℝ, Nonempty (A.Branch a) := by
  obtain ⟨q,C,hC,hW,hcap,δ,hδ,ht⟩ := A.short_inverse hr
  let a := max p.b₀ (-δ)
  have ha : a ∈ Ico p.b₀ 0 := ⟨le_max_left _ _,max_lt p.b₀_neg (neg_neg_of_pos hδ)⟩
  have ha' : p.lower ≤ a := by
    rw [p.lower_terminal A.terminal]
    exact (le_max_left _ _).trans ha.1
  let T := p.upper-p.lower
  let D := graphDomain (a-p.lower) T (radius p.R p.Cb T)
  have ht' : T = 0-p.lower := by rw [show T = p.upper-p.lower from rfl,p.upper_terminal A.terminal]
  have hD : D ⊆ C.e.target := by
    rintro ⟨s,x⟩ ⟨⟨hs,hs'⟩,hx⟩
    change a-p.lower < s at hs
    change s ≤ T at hs'
    change ‖x‖ < p.R - p.Cb*(T-s) at hx
    apply ht
    have hu : T - δ < s := by linarith [show -δ ≤ a from le_max_right _ _]
    exact ⟨⟨⟨(sub_nonneg.mpr ha').trans hs.le,hs'⟩,⟨hu,show s < T + δ from by linarith⟩⟩,
      mem_closedBall_zero_iff.mpr (hx.le.trans (sub_le_self _
        (mul_nonneg p.Cb_pos.le (sub_nonneg.mpr hs'))))⟩
  have hi (z : Model) (hz : z ∈ D) : A.registered.coord (C.e.symm z) = z := by
    rw [← hC,C.e.right_inv (hD hz)]
  have hc : ContinuousOn C.e.symm D := C.continuous_inv.mono hD
  have hm : MapsTo C.e.symm D A.shortRegion := fun _ hz => hW (C.e.map_target (hD hz))
  let η := fun z => A.Y (C.e.symm z) 0
  have hη : ContinuousOn η D := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn
    (A.registered.solution.smooth.continuous.comp_continuousOn hc)
  let P := fun z : Model => C.e.symm (z.1-p.lower,z.2)
  let H := fun z : Model => η (z.1-p.lower,z.2)
  have hP : shift p P = C.e.symm := by
    funext z
    simp only [shift,P,add_sub_cancel_right,Prod.mk.eta]
  have hH : shift p H = η := by
    funext z
    simp only [shift,H,add_sub_cancel_right,Prod.mk.eta]
  have hmem {z : Model} (hz : z ∈ p.E a) : P z ∈ A.shortRegion :=
    hm ((Branch.domain_iff (A := A) (a := a) z).mpr hz)
  refine ⟨a,⟨⟨ha,P,H,?_,?_,fun _ hz => (A.short_bounds (hmem hz)).1,
    fun _ hz => (A.short_bounds (hmem hz)).2⟩⟩⟩
  · rw [hP,hH]
    refine ⟨⟨hc,hη,fun z hz => congrArg Prod.fst (hi z hz),?_⟩,
      ⟨A.shortRegion,A.short_registration hr,hm⟩,?_⟩
    · intro z hz
      have hh : Einstein.spacePart (A.Y (C.e.symm z)) = z.2 := congrArg Prod.snd (hi z hz)
      exact (Einstein.point_spacePart _).symm.trans (congrArg (Einstein.point (η z)) hh)
    · intro x hx
      have hh : x ∈ closedBall (0:X) p.R :=
        mem_closedBall_zero_iff.mpr (le_of_lt (by simpa [radius] using hx))
      rw [show η _ = A.Y (C.e.symm (p.upper-p.lower,x)) 0 from rfl,hcap x hh,
        (A.cap_values hh).2.2,Einstein.point_time]
  · intro x hx
    change C.e.symm (0-p.lower,x) = _
    rw [← p.upper_terminal A.terminal]
    exact hcap x (mem_closedBall_zero_iff.mpr hx.le)

end TerminalSetting
end Curvature.Registration
