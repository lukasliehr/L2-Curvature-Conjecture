import Curvature.Registration.TerminalSetting
import Curvature.Registration.Crossing

/-!
# A working branch at the infimum of possible starts

For `st:fd034-2:terminal-infimum`, a parameter strictly above the
infimum belongs to an earlier branch. Agreement on overlaps makes
the choice immaterial. We glue in the original coordinates and
verify the graph conditions in the translated clock.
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

def unshift (p : CapParameters) {Z : Type*} (f : Model → Z) (z : Model) :=
  f (z.1-p.lower,z.2)

theorem shift_unshift (p : CapParameters) {Z : Type*} (f : Model → Z) :
    shift p (unshift p f) = f := by
  ext z
  simp [shift,unshift]

theorem unshift_shift (p : CapParameters) {Z : Type*} (f : Model → Z) :
    unshift p (shift p f) = f := by
  ext z
  simp [shift,unshift]

def dom (p : CapParameters) (a : ℝ) :=
  graphDomain (a-p.lower) (p.upper-p.lower) (radius p.R p.Cb (p.upper-p.lower))

include A in
theorem dom_iff (z : Model) : z ∈ dom p a ↔ (z.1+p.lower,z.2) ∈ p.E a := by
  rw [← Branch.domain_iff (A := A)]
  simp [dom]

theorem dom_near (hz : z ∈ dom p b) (a : ℝ) : dom p b ∈ 𝓝[dom p a] z := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((isOpen_Ioi.preimage continuous_fst).mem_nhds hz.1.1)] with y hy hy'
  exact ⟨⟨hy',hy.1.2⟩,hy.2⟩

private theorem paste {P : Model → M} {h : Model → ℝ} (hb : b ∈ Ico p.b₀ 0)
    (hcover : ∀ z ∈ p.E b, ∃ a, Nonempty (Branch A a) ∧ z ∈ p.E a)
    (he : ∀ z a, ∀ B : Branch A a, z ∈ p.E a → P z = B.P z ∧ h z = B.h z) :
    Nonempty (Branch A b) := by
  have hh (z) (hz : z ∈ dom p b) :
      ∃ (a : ℝ) (B : Branch A a), z ∈ dom p a ∧
        EqOn (shift p P) (shift p B.P) (dom p a) ∧
        EqOn (shift p h) (shift p B.h) (dom p a) := by
    obtain ⟨a,⟨B⟩,hm⟩ := hcover _ ((dom_iff (A := A) _).mp hz)
    exact ⟨a,B,(dom_iff (A := A) _).mpr hm,
      fun y hy => (he _ _ B ((dom_iff (A := A) y).mp hy)).1,
      fun y hy => (he _ _ B ((dom_iff (A := A) y).mp hy)).2⟩
  refine ⟨⟨hb,P,h,⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_⟩⟩
  · intro z hz
    obtain ⟨a,B,hm,he',_⟩ := hh z hz
    have hu := dom_near hm b
    exact ((B.graph.continuous _ hm).mono_of_mem_nhdsWithin hu).congr_of_eventuallyEq_of_mem
      (he'.eventuallyEq_of_mem hu) hz
  · intro z hz
    obtain ⟨a,B,hm,_,he'⟩ := hh z hz
    have hu := dom_near hm b
    exact ((B.graph.height_continuous _ hm).mono_of_mem_nhdsWithin hu).congr_of_eventuallyEq_of_mem
      (he'.eventuallyEq_of_mem hu) hz
  · intro z hz
    obtain ⟨a,B,hm,he',_⟩ := hh z hz
    rw [he' hm,B.graph.time _ hm]
  · intro z hz
    obtain ⟨a,B,hm,he',hh'⟩ := hh z hz
    rw [he' hm,hh' hm,B.graph.value _ hm]
  · let U := {W : Set M | R1 I g (d.physical.shift.clock t) A.Y A.ref.G A.ref.ν A.setup.U₁ W}
    refine ⟨⋃₀ U,⟨isOpen_sUnion (fun _ hw =>
      (show R1 I g _ _ _ _ _ _ from hw).openSet),?_⟩,?_⟩
    · intro q hq
      obtain ⟨W,hw,hm⟩ := mem_sUnion.mp hq
      exact (show R1 I g _ _ _ _ _ _ from hw).atPoint _ hm
    · intro z hz
      obtain ⟨a,B,hm,he',_⟩ := hh z hz
      obtain ⟨W,hw,hW⟩ := B.graph.registration
      rw [he' hm]
      exact mem_sUnion.mpr ⟨W,hw,hW hm⟩
  · intro x hx
    have ht : b-p.lower < p.upper-p.lower := sub_lt_sub_right
      (by rw [p.upper_terminal A.terminal]; exact hb.2) _
    obtain ⟨a,B,hm,_,he'⟩ := hh (p.upper-p.lower,x) ⟨⟨ht,le_rfl⟩,hx⟩
    exact (he' hm).trans (B.graph.terminal x hx)
  · intro x hx
    obtain ⟨a,⟨B⟩,hm⟩ := hcover (0,x) ⟨⟨hb.2,le_rfl⟩,by simpa [CapParameters.r] using hx⟩
    exact (he _ _ B hm).1.trans (B.cap x hx)
  · intro z hz
    obtain ⟨a,⟨B⟩,hm⟩ := hcover z hz
    rw [(he _ _ B hm).1]
    exact B.boost _ hm
  · intro z hz
    obtain ⟨a,⟨B⟩,hm⟩ := hcover z hz
    rw [(he _ _ B hm).2]
    exact B.height _ hm

theorem least (B : Branch A a)
    (hagree : ∀ {u v}, ∀ (C : Branch A u) (D : Branch A v) {z},
      z ∈ p.E u → z ∈ p.E v → C.P z = D.P z ∧ C.h z = D.h z) :
    ∃ b, Nonempty (Branch A b) ∧ ∀ u, Branch A u → b ≤ u := by
  classical
  let starts := {u | Nonempty (Branch A u)}
  have hs : starts.Nonempty := ⟨a,⟨B⟩⟩
  have hl : p.b₀ ∈ lowerBounds starts := fun _ h => h.some.start.1
  let b := sInf starts
  have hle (u : ℝ) (C : Branch A u) : b ≤ u :=
    csInf_le ⟨_,hl⟩ (show u ∈ starts from ⟨C⟩)
  have hb : b ∈ Ico p.b₀ 0 := ⟨le_csInf hs hl,(hle _ B).trans_lt B.start.2⟩
  have hcover (z) (hz : z ∈ p.E b) : ∃ u, Nonempty (Branch A u) ∧ z ∈ p.E u := by
    obtain ⟨u,hu,hu'⟩ := exists_lt_of_csInf_lt hs hz.1.1
    exact ⟨u,hu,⟨hu',hz.1.2⟩,hz.2⟩
  have pick (z : Model) : ∃ (q : M) (r : ℝ), ∀ u, ∀ C : Branch A u,
      z ∈ p.E u → q = C.P z ∧ r = C.h z := by
    by_cases hz : ∃ u, Nonempty (Branch A u) ∧ z ∈ p.E u
    · obtain ⟨u,⟨C⟩,hm⟩ := hz
      exact ⟨C.P z,C.h z,fun _ D hn => hagree C D hm hn⟩
    exact ⟨B.P z,B.h z,fun u C hm => (hz ⟨u,⟨C⟩,hm⟩).elim⟩
  choose P h he using pick
  exact ⟨b,paste hb hcover he,hle⟩

end Infimum
end TerminalSetting
end Curvature.Registration
