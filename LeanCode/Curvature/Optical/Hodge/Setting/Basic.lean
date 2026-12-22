import Curvature.Optical.ClosedData
import Curvature.Optical.BroadFace
import Curvature.Optical.Cut
import Curvature.Optical.SectionCurl.Commutator.Rotation.Basic
import Curvature.Angular.Sphere

/-!
# Transported geometry for the Hodge estimates

Definition `st:hodge:setting`, parts (1)–(4). The geometry has a
time-preserving diffeomorphism onto the whole level in the phase
domain. Its coordinate orientation and the spacetime normalization
are separate conditions of the framed setting. Metric comparison is
not required for the geometric identities.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Optical.Hodge

open ClosedData
open Sharp (X)
open Sharp.Frame (Basis₂ basis SlabField)

structure Geometry (s : ℝ) (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] where
  time : s ∈ Ioc 0 1
  d : ClosedData 0 s E M
  o : d.Oriented
  direction : Angular.Sphere
  label : ℝ
  x : ℝ × X → M
  P : Transported d univ x label
  whole : BijOn P.Φ (cylinder 0 s X) {p ∈ d.domain | d.U p = label}
  inverse : ∀ ρ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ z ∈ cylinder 0 s X, x z ∈ ρ.source →
    ∃ (Y : ℝ × E → X) (W : Set (ℝ × E)), IsOpen W ∧ P.ΦIn ρ z ∈ W ∧
      ContDiffOn ℝ ∞ Y W ∧
      ∀ y ∈ cylinder 0 s X, x y ∈ ρ.source → P.ΦIn ρ y ∈ W → Y (P.ΦIn ρ y) = y.2

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ}

namespace Geometry

variable (G : Geometry s E M) {t : ℝ} {z : ℝ × X}

def u := -G.d.U
def u₀ := -G.label
def face : Set (ℝ × M) := {p ∈ G.d.domain | G.u p = G.u₀}
abbrev Φ := G.P.Φ
abbrev Z := G.P.Z
abbrev γ := G.P.γ
abbrev A := G.P.A
abbrev n := G.P.n
abbrev χ := G.P.χ
abbrev K := G.P.K
abbrev Dt {r q : ℕ} (F : SlabField r q) := G.P.Dt F

theorem on_face (hz : z ∈ cylinder 0 s X) : z ∈ G.P.domain := ⟨hz,mem_univ _⟩

theorem mem (hz : z ∈ cylinder 0 s X) : G.Φ z ∈ G.d.domain := G.P.mem (G.on_face hz)

theorem bijective : BijOn G.Φ (cylinder 0 s X) G.face := by
  simpa only [face,u,u₀,Pi.neg_apply,neg_inj] using G.whole

def level (ht : t ∈ Icc 0 s) := (G.d.cutLevel ht).level G.u₀

theorem level_iff (ht : t ∈ Icc 0 s) (x : M) : x ∈ G.level ht ↔ (t,x) ∈ G.face :=
  ⟨fun h => ⟨⟨ClosedData.mem ht,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩

theorem slice (ht : t ∈ Icc 0 s) : BijOn (fun y => G.x (t,y)) univ (G.level ht) := by
  refine ⟨fun y _ => (G.level_iff ht _).mpr (G.bijective.mapsTo (ClosedData.mem (p := (t,y)) ht)),?_,?_⟩
  · intro y _ y' _ he
    exact congrArg Prod.snd (G.bijective.injOn (x₁ := (t,y)) (x₂ := (t,y'))
      (ClosedData.mem ht) (ClosedData.mem ht) (Prod.ext rfl he))
  · intro x hx
    obtain ⟨⟨t',y⟩,_,he⟩ := G.bijective.surjOn ((G.level_iff ht _).mp hx)
    have ht' : t' = t := congrArg Prod.fst he
    subst t'
    exact ⟨y,mem_univ _,congrArg Prod.snd he⟩

def cut (ht : t ∈ Icc 0 s) : G.d.Cut ht G.u₀ where
  orientation := G.o
  nonempty := ⟨G.x (t,0),(G.slice ht).mapsTo (mem_univ _)⟩

def ofBroad {Λ : ℝ} (H : BroadFace.Chart s Λ E M) (w : Angular.Sphere) :
    Geometry s E M where
  time := H.time
  d := H.d
  o := H.o
  direction := w
  label := H.u
  x := H.x
  P := H.transport
  whole := by
    have he : H.d.domain = cylinder 0 s M := inter_eq_self_of_subset_left H.full
    rw [he]
    exact H.whole
  inverse := H.inverse

end Geometry

/-- Smooth parallel orthonormal columns, before either sign constraint. -/
structure Parallel (G : Geometry s E M) (e : ℝ → X → Basis₂) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × X => e z.1 z.2 i) (cylinder 0 s X)
  ortho : ∀ t ∈ Icc 0 s, ∀ y i j,
    G.γ (t,y) (e t y i) (e t y j) = if i = j then 1 else 0
  derivative : ∀ t ∈ Icc 0 s, ∀ y i, HasDerivWithinAt (fun r => e r y i)
    (-(G.A (t,y) (e t y i))) (Icc 0 s) t

structure Setting (s : ℝ) (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    extends Geometry s E M where
  e : ℝ → X → Basis₂
  parallel : Parallel toGeometry e
  positive : ∀ t ∈ Icc 0 s, ∀ y, 0 < (Tensor.transition (e t y) basis).det
  oriented : ∀ z, ∀ hz : z ∈ cylinder 0 s X, let p := toGeometry.Φ z
    d.volume o p (toGeometry.mem hz)
      ![d.T p,d.V p,(0,toGeometry.Z z (e z.1 z.2 0)),(0,toGeometry.Z z (e z.1 z.2 1))] = 1

namespace Setting

variable (H : Setting s E M)

def frameMatrix (z : ℝ × X) := Tensor.transition (H.e z.1 z.2) basis
def Γ := H.P.rotation H.e

def list {r q : ℕ} (F : SlabField r q) (z : ℝ × X) :=
  Sharp.Frame.components (H.e z.1 z.2) r q (F z)

end Setting
end Curvature.Optical.Hodge
