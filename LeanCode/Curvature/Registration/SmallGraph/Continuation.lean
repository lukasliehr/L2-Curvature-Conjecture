import Curvature.Registration.SmallGraph.Continuation.Glue
import Curvature.Registration.Crossing

/-!
# Continuation of small registered graphs

Step 3 of `st:fe001-1:graphs`. The hypotheses on an arbitrary
admissible branch are separated from the continuation argument.
Crossing supplies the new layer in the prescribed open margin,
including at the old lower time. On the old layer the original
section, and in particular the terminal lift, is unchanged.
-/

open Filter Module Set Metric IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.SmallGraph

open Harmonic (X)
open Temporal (Leaf Model)
open Scalar (Target)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
variable {E B M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace B] [TopologicalSpace M] [ChartedSpace B M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E B} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {P : Type*} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace Target P] [IsManifold D₄ ∞ P]

variable {h : Physical I g J t F 0 T γ} {c : J} {R : Reference P}
    {d : Setting h c R} {W H : Set M} {pstar : X → M}
    {b : ℝ} {ψ φ : Model → M} {η κ : Model → ℝ}

theorem coordinate_injection (f : Registered d) (p : M) (hp : R1At I g t f.Y R.G R.ν d.U₁ p) :
    ∃ U ∈ 𝓝 p, InjOn (coordinates t f.Y) U := by
  obtain ⟨a,ha⟩ := h.clock_inverse d.smooth (spatial_extensions f.solution.extensions)
    (h.coordinates_invertible f.solution.smooth d.axis hp)
  refine ⟨a.e.source,a.open_source.mem_nhds a.mem,?_⟩
  rw [← show ⇑a.e = coordinates t f.Y from ha]
  exact a.e.injOn

theorem earlier_branch {f : Registered d} (ho : IsOpen W) (hs : W ⊆ H)
    (hb : Branch I g t f.Y R.G R.ν d.U₁ H pstar b T ψ η)
    (he : Crossing.Conclusion f 4 5 b 4 4 ψ η φ κ)
    (hrim : ∀ x ∈ closedBall (0:X) (radius 4 5 T b), φ (b,x) ∈ W) (hpos : 0 < b) :
    ∃ a φ κ, a < b ∧ Branch I g t f.Y R.G R.ν d.U₁ H pstar a T φ κ := by
  obtain ⟨δ,φ',κ',hδ,_,hr,hg,hold,_,hnew,_⟩ := he.positive hpos W ho hrim
  refine ⟨b-δ,φ',κ',sub_lt_self _ hδ,hg,hr.lower,?_,?_⟩
  · intro x hx
    exact (hold (top_mem hb.lower.2 hx)).trans (hb.top _ hx)
  · intro z hz
    rcases le_or_gt z.1 b with ht|ht
    · exact hs (hnew ⟨hz,ht⟩)
    have hm : z ∈ graphDomain b T (radius 4 5 T) := ⟨⟨ht,hz.1.2⟩,hz.2⟩
    rw [hold hm]
    exact hb.margin hm

/-- The extra predicate is represented by H. It need not be closed
here since the strict bound at every lift point is supplied explicitly. -/
theorem continuation (f : Registered d) (hR : 0 < radius 4 5 T 0)
    (ho : IsOpen W) (hs : W ⊆ H)
    (hstart : ∃ b ψ η, Branch I g t f.Y R.G R.ν d.U₁ H pstar b T ψ η)
    (hb : ∀ b ψ η, Branch I g t f.Y R.G R.ν d.U₁ H pstar b T ψ η →
      Bounds I g t f.Y R.G R.ν d.Q₁ 4 4 ψ (graphDomain b T (radius 4 5 T)))
    (hrim : ∀ b ψ η φ κ, Branch I g t f.Y R.G R.ν d.U₁ H pstar b T ψ η →
      Crossing.Conclusion f 4 5 b 4 4 ψ η φ κ →
      ∀ x ∈ closedBall (0:X) (radius 4 5 T b), φ (b,x) ∈ W) :
    ∃ ψ η φ κ, Branch I g t f.Y R.G R.ν d.U₁ H pstar 0 T ψ η ∧
      Crossing.Conclusion f 4 5 0 4 4 ψ η φ κ ∧
      MapsTo φ (Crossing.edgeDomain 0 T (radius 4 5 T)) H ∧
      ∀ x : X, ‖x‖ < 4 → φ (T,x) = pstar x := by
  obtain ⟨b,ψ,η,hb',hle⟩ := least_branch (coordinate_injection f) hstart
  obtain ⟨φ,κ,he⟩ := Crossing.crossing_cap (hb'.radius_data hR) (le_refl 4)
    (by norm_num : (4:ℝ) < 5) hb'.toGraph (hb _ _ _ hb')
  have hm := hrim _ _ _ _ _ hb' he
  have hz : b = 0 := by
    by_contra hn
    obtain ⟨a,φ',κ',ha,hk⟩ := earlier_branch ho hs hb' he hm (hb'.lower.1.lt_of_ne (Ne.symm hn))
    exact ha.not_ge (hle a φ' κ' hk)
  subst b
  refine ⟨ψ,η,φ,κ,hb',he,?_,fun x hx =>
    (he.old (top_mem hb'.lower.2 hx)).trans (hb'.top _ hx)⟩
  rintro ⟨s,x⟩ (hx|hx)
  · rw [he.old hx]
    exact hb'.margin hx
  · have hs' : s = 0 := hx.1
    subst s
    exact hs (hm x hx.2)

end Curvature.Registration.SmallGraph
