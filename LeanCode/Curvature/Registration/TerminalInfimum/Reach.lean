import Curvature.Registration.TerminalInfimum.Margins

/-!
# Continuation below any positive translated lower time

For `st:fd034-2:terminal-infimum`, prescribe the open neighbourhood
only after passing all estimates to the lifted closed ball. The new
part of the lift satisfies the working inequalities in this set.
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

namespace Infimum

theorem lower_eq (hs : p.σ = -1) (hl : p.ℓ ≤ p.c) : p.b₀ = p.lower := by
  rw [CapParameters.b₀,p.lower_terminal hs,max_eq_left (neg_le_neg hl)]

theorem earlier (B : Branch A a) (hl : p.ℓ ≤ p.c)
    (hB : ∀ z ∈ p.E a, margin A (B.P z)) {P : Model → M} {h : Model → ℝ}
    (L : Lift B P h) (ha : p.b₀ < a) :
    ∃ c, c < a ∧ Nonempty (Branch A c) := by
  rw [lower_eq A.terminal hl] at ha
  obtain ⟨δ,φ,κ,hδ,hδ',_,hg,hold,hk,hnew,_⟩ :=
    L.positive (sub_pos.mpr ha) (strict A) (strict_open A) (rim_strict B hB L)
  have he : a-δ-p.lower = a-p.lower-δ := by ring
  have hold' (z) (hz : z ∈ p.E a) :
      unshift p φ z = B.P z ∧ unshift p κ z = B.h z := by
    have hu := (Branch.domain_iff (A := A) (a := a) z).mpr hz
    exact ⟨(hold hu).trans (congrFun (unshift_shift p B.P) z),
      (hk hu).trans (congrFun (unshift_shift p B.h) z)⟩
  have hn (z) (hz : z ∈ p.E (a-δ)) (ha' : z.1 ≤ a) :
      unshift p φ z ∈ strict A ∧ A.Y (unshift p φ z) 0 = unshift p κ z := by
    have hu := (Branch.domain_iff (A := A) (a := a-δ) z).mpr hz
    rw [he] at hu
    refine ⟨hnew ⟨hu,sub_le_sub_right ha' _⟩,?_⟩
    exact congrArg (fun w : Target => w 0) (hg.value _ hu)
  have hab := sub_lt_self a hδ
  refine ⟨a-δ,hab,⟨⟨⟨?_,hab.trans B.start.2⟩,unshift p φ,unshift p κ,?_,?_,?_,?_⟩⟩⟩
  · rw [lower_eq A.terminal hl]
    linarith
  · rw [he,shift_unshift,shift_unshift]
    exact hg
  · intro x hx
    have hm : (0,x) ∈ p.E a := ⟨⟨B.start.2,le_rfl⟩,by simpa [CapParameters.r] using hx⟩
    exact (hold' _ hm).1.trans (B.cap _ hx)
  · intro z hz
    rcases le_or_gt z.1 a with h|h
    · exact le_of_lt (hn z hz h).1.1.2
    have hm : z ∈ p.E a := ⟨⟨h,hz.1.2⟩,hz.2⟩
    rw [(hold' z hm).1]
    exact B.boost z hm
  · intro z hz
    rcases le_or_gt z.1 a with h|h
    · rw [← (hn z hz h).2]
      exact Ioo_subset_Icc_self (hn z hz h).1.2
    have hm : z ∈ p.E a := ⟨⟨h,hz.1.2⟩,hz.2⟩
    rw [(hold' z hm).2]
    exact B.height z hm

def Improved (B : Branch A a) : Prop :=
  (∀ z ∈ p.E a, margin A (B.P z)) ∧
  Bounds I g (d.physical.shift.clock t) A.Y A.ref.G A.ref.ν p.Q₁ (9/8) (5*p.C₀)
    (shift p B.P) (dom p a)

theorem reaches (B : Branch A a) (hl : p.ℓ ≤ p.c) (hB : Improved B)
    (hmin : ∀ u, Branch A u → a ≤ u) :
    a = p.b₀ ∧ ∃ P h, Lift B P h := by
  have hC : 5*p.C₀ < p.Cb := by linarith [p.margin,le_max_right p.C₁ (5*p.C₀)]
  have hb := hB.2
  rw [← A.box] at hb
  obtain ⟨P,h,L⟩ := Crossing.crossing_cap (f := A.registered) (radius_data B)
    (by norm_num : (9:ℝ)/8 ≤ 4) hC B.graph hb
  refine ⟨?_,P,h,L⟩
  refine (B.start.1.eq_of_not_lt ?_).symm
  intro ha
  obtain ⟨c,hc,⟨D⟩⟩ := earlier B hl hB.1 L ha
  exact hc.not_ge (hmin c D)

end Infimum
end TerminalSetting
end Curvature.Registration
