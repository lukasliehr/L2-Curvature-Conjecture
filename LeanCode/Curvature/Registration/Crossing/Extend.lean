import Curvature.Registration.Crossing.Common
import Curvature.Registration.Crossing.Extend.Glue
import Curvature.Registration.Crossing.Extend.Local
import Curvature.Registration.Crossing.Extend.Strict

/-!
# Extension across a positive cut

For step 5 of `sc:registration:crossing-cap`, lower registration is
needed only on the short open lower cone. The compact cap supplies
the cut values, and the original graph supplies the upper layer.
The width is chosen after all data including the prescribed open
neighbourhood. On the old closed-time domain the spatial inequality
remains strict at the cut.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)

local notation "S" => 𝓘(ℝ,X)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Y : M → Einstein.X} {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ : Set Einstein.X} {ψ ψ' : Model → M} {η η' : Model → ℝ}
    {W : Set M} {R₀ Cb b T : ℝ}

variable {ψb : X → M} {e : OpenPartialHomeomorph M Model} {δ : ℝ} {R : ℝ → ℝ}

theorem CommonInverse.extend
    (h : CommonInverse I t Y U₁ b T (radius R₀ Cb T) ψ ψb W e)
    (P : Physical I g J t F 0 T γ) (hs : P.Smooth)
    (hY : ContMDiff I B ∞ Y) (h₀ : FutureAxis G N₀ U₁)
    (hg : Graph I g t Y G N₀ U₁ b T (radius R₀ Cb T) ψ η)
    (hR : Radius R₀ Cb b T) (hb : 0 < b)
    (hcap : ∀ x ∈ closedBall (0:X) (radius R₀ Cb T b), R1At I g t Y G N₀ U₁ (ψb x))
    (hδ : 0 < δ)
    (hnew : ∀ z : Model, z.1 ∈ Ioo (b-δ) b → ‖z.2‖ < radius R₀ Cb T z.1 →
      R1At I g t Y G N₀ U₁ (e.symm z)) :
    ∃ (d : ℝ) (φ : Model → M) (κ : Model → ℝ),
      0 < d ∧ d ≤ δ ∧ d < b ∧ Radius R₀ Cb (b-d) T ∧
      Graph I g t Y G N₀ U₁ (b-d) T (radius R₀ Cb T) φ κ ∧
      EqOn φ ψ (graphDomain b T (radius R₀ Cb T)) ∧
      EqOn κ η (graphDomain b T (radius R₀ Cb T)) ∧
      MapsTo φ {z ∈ graphDomain (b-d) T (radius R₀ Cb T) | z.1 ≤ b} W ∧
      (∀ x : X, ‖x‖ < radius R₀ Cb T b → φ (b,x) = ψb x) ∧
      InjOn φ (graphDomain (b-d) T (radius R₀ Cb T)) ∧
      InjOn (fun z : Model => Einstein.point (κ z) z.2)
        (graphDomain (b-d) T (radius R₀ Cb T)) := by
  obtain ⟨d,hd,hdδ,hdb,hR',hsub,hu⟩ := h.width hR hb hδ
  have ha := h.layer_registration hg hcap hnew hdδ hu
  have hφ := h.join_graph hg hR.lower.2 hR.continuous hd hY.continuous hsub
    (fun z hz ht => (hu z hz ht).2) ha
  refine ⟨d,_,_,hd,hdδ,hdb,hR',hφ,join_old,?_,?_,?_,hφ.toSectionOn.injective,
    hφ.target_injective P hs hY h₀ hR'⟩
  · intro z hz
    dsimp only
    rw [join_old hz,hg.value z hz,Einstein.point_time]
  · intro z hz
    rw [join_lower hz.2]
    exact h.subset (e.map_target (hsub (layer_lower hd hz.1 hz.2)))
  · intro x hx
    rw [join_lower (show (b,x).1 ≤ b from le_rfl)]
    exact (h.cap x (mem_closedBall_zero_iff.mpr hx.le)).2

namespace Crossing.Extension

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [IsManifold I ∞ M] in
theorem near_registration (h : Extension t Y b T R ψ η ψ' η')
    {φ : Model → M} {κ : Model → ℝ} {d : ℝ} (hd : 0 < d)
    (hg : Graph I g t Y G N₀ U₁ (b-d) T R φ κ) (hold : EqOn φ ψ (graphDomain b T R))
    (hcut : ∀ x : X, ‖x‖ < R b → φ (b,x) = ψ' (b,x)) :
    ∃ U, R1 I g t Y G N₀ U₁ U ∧ MapsTo ψ' (ballDomain b T R) U := by
  obtain ⟨U,hu,hm⟩ := hg.registration
  refine ⟨U,hu,?_⟩
  rintro ⟨s,x⟩ hz
  have he : ψ' (s,x) = φ (s,x) := by
    rcases (show b ≤ s from hz.1.1).eq_or_lt with rfl|hs
    · exact (hcut x hz.2).symm
    have hz' : (s,x) ∈ graphDomain b T R := ⟨⟨hs,hz.1.2⟩,hz.2⟩
    exact (h.old hz').trans (hold hz').symm
  rw [he]
  exact hm (ball_subset_graph (sub_lt_self b hd) hz)

theorem local_inverse (h : Extension t Y b T R ψ η ψ' η')
    (P : Physical I g J t F 0 T γ) (hs : P.Smooth)
    (hY : ContMDiff I B ∞ Y) (he : HasChartExtensions I B Y) (h₀ : FutureAxis G N₀ U₁)
    (hW : ∃ U, R1 I g t Y G N₀ U₁ U ∧ MapsTo ψ' (ballDomain b T R) U)
    (z : Model) (hz : z ∈ ballDomain b T R) :
    ∃ c : Temporal.ClockChart I J t (ψ' z), ⇑c.e = coordinates t Y ∧ z ∈ c.e.target ∧
      ∀ᶠ u in 𝓝[ballDomain b T R] z, u ∈ c.e.target ∧ c.e.symm u = ψ' u := by
  obtain ⟨U,hu,hm⟩ := hW
  exact h.on_ball.local_inverse P hs hY he h₀ (fun _ hw => hu.atPoint _ (hm hw)) z hz

end Crossing.Extension
end Curvature.Registration
