import Curvature.Registration.Crossing.Inversion
import Curvature.Registration.Crossing.Identify
import Curvature.Registration.Crossing.Extend

/-!
# Continuation of a registered graph through its lower cap

Proposition 32.10. The full rim is included in the limiting
identities. The local inverse and the open isometry neighbourhood
are asserted at the strict spatial inequality. The width for a
positive lower time may depend on the prescribed neighbourhood.

See `sc:registration:crossing-cap`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {P : Type*} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace Target P] [IsManifold D₄ ∞ P]

variable {h : Physical I g J t F 0 T γ} {c : J} {R : Reference P}
    {Y : M → Target} {L : ∀ p : M, TangentSpace I p →L[ℝ] Target}

namespace Crossing

open Metric

variable {b R₀ Cb C Γ δ w : ℝ} {e : OpenPartialHomeomorph M Model}
    {ψ : Model → M} {ψb : X → M} {W V : Set M} {D : Gauge.Map}
    {d : Setting h c R} {f : Registered d}


variable {η η' : Model → ℝ} {ψ' : Model → M}

def Continues (f : Registered d) (R₀ Cb b : ℝ)
    (ψ : Model → M) (η : Model → ℝ) (ψ' : Model → M) : Prop :=
  ∀ W : Set M, IsOpen W → (∀ x ∈ closedBall (0:X) (radius R₀ Cb T b), ψ' (b,x) ∈ W) →
    ∃ (δ : ℝ) (φ : Model → M) (κ : Model → ℝ), 0 < δ ∧ δ < b ∧ Radius R₀ Cb (b-δ) T ∧
      Graph I g t f.Y R.G R.ν d.U₁ (b-δ) T (radius R₀ Cb T) φ κ ∧
      EqOn φ ψ (graphDomain b T (radius R₀ Cb T)) ∧ EqOn κ η (graphDomain b T (radius R₀ Cb T)) ∧
      MapsTo φ {z ∈ graphDomain (b-δ) T (radius R₀ Cb T) | z.1 ≤ b} W ∧
      (∀ x : X, ‖x‖ < radius R₀ Cb T b → φ (b,x) = ψ' (b,x)) ∧
      InjOn φ (graphDomain (b-δ) T (radius R₀ Cb T)) ∧
      InjOn (fun z : Model => Einstein.point (κ z) z.2) (graphDomain (b-δ) T (radius R₀ Cb T))

structure Conclusion (f : Registered d) (R₀ Cb b Γ C : ℝ)
    (ψ : Model → M) (η : Model → ℝ) (ψ' : Model → M) (η' : Model → ℝ) : Prop
    extends Extension t f.Y b T (radius R₀ Cb T) ψ η ψ' η' where
  data : ∀ z ∈ edgeDomain b T (radius R₀ Cb T),
    ClosedData I g t f.Y f.L R.G R.ν d.U₁ d.Q₁ Γ C (ψ' z)
  invertible : ∀ x ∈ closedBall (0:X) (radius R₀ Cb T b),
    (mfderiv I 𝓘(ℝ,Model) (coordinates t f.Y) (ψ' (b,x))).IsInvertible
  bounds : Bounds I g t f.Y R.G R.ν d.Q₁ Γ C ψ' (ballDomain b T (radius R₀ Cb T))
  terminal : ∀ x : X, ‖x‖ < radius R₀ Cb T T → η' (T,x) = 0
  positive : 0 < b → Continues f R₀ Cb b ψ η ψ'
  neighborhood : ∃ U, R1 I g t f.Y R.G R.ν d.U₁ U ∧ MapsTo ψ' (ballDomain b T (radius R₀ Cb T)) U
  inverse : ∀ z ∈ ballDomain b T (radius R₀ Cb T),
    ∃ a : Temporal.ClockChart I J t (ψ' z), ⇑a.e = coordinates t f.Y ∧ z ∈ a.e.target ∧
      ∀ᶠ u in 𝓝[ballDomain b T (radius R₀ Cb T)] z, u ∈ a.e.target ∧ a.e.symm u = ψ' u

variable (hr : Radius R₀ Cb b T) (hΓ : Γ ≤ 4) (hC : C < Cb)
    (gr : Graph I g t f.Y R.G R.ν d.U₁ b T (radius R₀ Cb T) ψ η)
    (hb : Bounds I g t f.Y R.G R.ν d.Q₁ Γ C ψ (graphDomain b T (radius R₀ Cb T)))

include hr hΓ hC gr hb

theorem positive_cap (ht : 0 < b) (he : Extension t f.Y b T (radius R₀ Cb T) ψ η ψ' η')
    (hd : ∀ z ∈ edgeDomain b T (radius R₀ Cb T),
      ClosedData I g t f.Y f.L R.G R.ν d.U₁ d.Q₁ Γ C (ψ' z)) :
    Continues f R₀ Cb b ψ η ψ' := by
  intro W hw hk
  have hc := fun x (hx : x ∈ closedBall (0:X) (radius R₀ Cb T b)) => hd (b,x) (edge_mem hx)
  obtain ⟨e,Hc⟩ := h.common_inverse d.smooth f.solution.smooth d.axis d.open₁ gr hr ht he
    (fun x hx => (hc x hx).r1) hw hk
  obtain ⟨w,hw',hnew⟩ := lower_registration Hc hr hc ht hΓ hb.positive hC gr
  obtain ⟨δ,φ,κ,hδ,_,H⟩ := Hc.extend h d.smooth f.solution.smooth d.axis gr hr ht
    (fun x hx => (hc x hx).r1) hw' hnew
  exact ⟨δ,φ,κ,hδ,H⟩

theorem crossing_cap : ∃ ψ' η', Conclusion f R₀ Cb b Γ C ψ η ψ' η' := by
  obtain ⟨hc,hd,hf⟩ := containment h d.smooth f.solution.smooth f.solution.extensions d.axis
    hr hC gr hb R.isMetricOn d.subV d.B_eq d.B_smooth d.B_bound f.line f.terminal
    f.solution.linear d.compact₁ d.inner (R.ν_smooth.continuousOn.mono (d.inner.trans d.subV))
    (fun y hy => R.ν_unit y (d.subV (d.inner hy)))
  obtain ⟨φ,κ,he,H⟩ := inversion h d.smooth f.solution.smooth f.solution.extensions d.axis
    hr gr hc hd hf
  have hpos := fun ht => positive_cap hr hΓ hC gr hb ht he H
  have hn : ∃ U, R1 I g t f.Y R.G R.ν d.U₁ U ∧ MapsTo φ (ballDomain b T (radius R₀ Cb T)) U := by
    rcases hr.lower.1.eq_or_lt with ht|ht
    · subst b
      have hh := initial_face h d.smooth f.solution.smooth f.solution.extensions d.axis hr hb he H
      exact ⟨_,hh.2,mapsTo_image _ _⟩
    obtain ⟨δ,φ',κ',hδ,_,_,hg,hold,_,_,hcut,_⟩ := hpos ht univ isOpen_univ (fun _ _ => trivial)
    exact he.near_registration hδ hg hold hcut
  have H' := fun z (hz : z ∈ ballDomain b T (radius R₀ Cb T)) => H z (ball_subset_edge hz)
  refine ⟨φ,κ,he,H,fun x hx => (H _ (edge_mem hx)).coordinates_invertible h f.solution.smooth d.axis,
    ⟨hb.one,hb.positive,fun z hz => (H' z hz).lapse,fun z hz => (H' z hz).tilt,
      fun z hz => (H' z hz).speed,fun z hz => (H' z hz).mem⟩,?_,hpos,hn,
    he.local_inverse h d.smooth f.solution.smooth f.solution.extensions d.axis hn⟩
  intro x hx
  exact (he.height_old (show (T,x) ∈ graphDomain b T (radius R₀ Cb T) from
    ⟨⟨hr.lower.2,le_rfl⟩,hx⟩)).trans (gr.terminal x hx)

end Crossing
end Curvature.Registration
