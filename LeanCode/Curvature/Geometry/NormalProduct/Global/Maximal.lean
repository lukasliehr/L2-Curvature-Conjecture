import Curvature.Geometry.NormalProduct.Global.Window

/-!
# Maximal clock-normal orbits

For `st:main:normal-product`, take the union of the relatively open
solution intervals through one point. Overlap uniqueness defines one
orbit there and ensures every local orbit intersecting it is contained
in its graph.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ}
    {D D' : Set ℝ} {γ η : ℝ → M} {s : ℝ} {p q : M}

namespace Orbit

/-- A relatively open solution interval through p. -/
structure Through (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (J : Time.Domain) (t : M → ℝ) (p : M) (D : Set ℝ) (γ : ℝ → M) : Prop where
  window : Window J D
  mem : t p ∈ D
  initial : γ (t p) = p
  solution : Orbit I g t D γ

/-- Maximality includes agreement with every other local solution
through the same point. -/
structure Maximal (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (J : Time.Domain) (t : M → ℝ) (p : M) (D : Set ℝ) (γ : ℝ → M)
    : Prop extends Through I g J t p D γ where
  covers : ∀ {D' η}, Through I g J t p D' η → D' ⊆ D ∧ EqOn γ η D'

def Agree (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ) : Prop :=
  ∀ {D D' : Set ℝ} {γ η : ℝ → M}, Orbit I g t D γ → Orbit I g t D' η →
    D.OrdConnected → D'.OrdConnected → ∀ {s}, s ∈ D → s ∈ D' → γ s = η s → EqOn γ η (D ∩ D')

theorem exists_maximal (hu : Agree I g t) (h : Through I g J t p D γ) :
    ∃ (L : Time.Domain) (ζ : ℝ → M), Maximal I g J t p L.carrier ζ := by
  classical
  let R := {r : ℝ | ∃ W η, Through I g J t p W η ∧ r ∈ W}
  have hm : t p ∈ R := ⟨D,γ,h,h.mem⟩
  have hw : Window J R := by
    constructor
    · rintro _ ⟨_,_,hd,hr⟩
      exact hd.window.subset hr
    · constructor
      rintro u ⟨D₁,γ₁,h₁,h₁'⟩ v ⟨D₂,γ₂,h₂,h₂'⟩ r hr
      have hh := h₁.window.union h₂.window h₁.mem h₂.mem
      rcases hh.connected.out (Or.inl h₁') (Or.inr h₂') hr with hr'|hr'
      · exact ⟨D₁,γ₁,h₁,hr'⟩
      · exact ⟨D₂,γ₂,h₂,hr'⟩
    · rintro _ ⟨K,η,hk,hr⟩
      exact mem_of_superset (hk.window.near _ hr) fun _ hx => ⟨K,η,hk,hx⟩
  have hx (r) (hr : r ∈ R) : ∃ η, ∃ K, Through I g J t p K η ∧ r ∈ K := by
    obtain ⟨K,η,hk,hk'⟩ := hr
    exact ⟨η,K,hk,hk'⟩
  let ζ := fun r => if hr : r ∈ R then (hx r hr).choose r else p
  have he {K η} (hk : Through I g J t p K η) : EqOn ζ η K := by
    intro r hr
    have hr' : r ∈ R := ⟨K,η,hk,hr⟩
    rw [show ζ r = (hx r hr').choose r from dif_pos hr']
    obtain ⟨W,hw',hrw⟩ := (hx r hr').choose_spec
    exact hu hw'.solution hk.solution hw'.window.connected hk.window.connected hw'.mem hk.mem
      (hw'.initial.trans hk.initial.symm) ⟨hrw,hr⟩
  have hor : Orbit I g t R ζ := by
    apply of_local hw
    rintro r ⟨K,η,hk,hr⟩
    exact ⟨K,hr,hk.window.near _ hr,hk.solution.congr (he hk)⟩
  let L : Time.Domain := ⟨⟨R,hw.connected⟩,hw.proper hm⟩
  refine ⟨L,ζ,⟨hw,hm,(he h h.mem).trans h.initial,hor⟩,?_⟩
  exact fun {K η} hk => ⟨fun _ hr => ⟨K,η,hk,hr⟩,he hk⟩

theorem Maximal.extend (h : Maximal I g J t p D γ) (hu : Agree I g t)
    (hw : Window J D') (hη : Orbit I g t D' η)
    (hs : s ∈ D) (hs' : s ∈ D') (he : γ s = η s) :
    D' ⊆ D ∧ EqOn γ η D' := by
  have hh := hu h.solution hη h.window.connected hw.connected hs hs' he
  obtain ⟨ζ,hζ,h₁,h₂⟩ := h.solution.glue hη h.window hw hs hs' hh
  have ht : Through I g J t p (D ∪ D') ζ :=
    ⟨h.window.union hw hs hs',Or.inl h.mem,(h₁ h.mem).trans h.initial,hζ⟩
  have hc := h.covers ht
  exact ⟨subset_union_right.trans hc.1,(hc.2.mono subset_union_right).trans h₂⟩

end Orbit
end Curvature.Temporal
