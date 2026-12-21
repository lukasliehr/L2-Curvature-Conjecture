import Curvature.Registration.SmallGraph.Cylinders
import Curvature.Registration.SmallGraph.Result

/-!
# Setting up the terminal registration

For `st:fe001-1:graphs` take the spatial coordinates of the prescribed
diffeomorphism as the terminal chart. Its inverse maps the closed
four-ball into the interior of the plateau. The map into the reference
manifold is obtained by inserting time zero and applying the inverse
reference chart.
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

namespace SmallGraph

open Sobolev (axis)

variable {d : Setting h c R} {f : Registered d} {a B A ε b : ℝ} {pstar : X → M}
    {ψ : Model → M} {η : Model → ℝ}

open Metric
open Einstein (point spacePart spacetime)

variable {e : OpenPartialHomeomorph (Leaf J t c) X}

section
omit [T2Space M] [SecondCountableTopology M] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J, ChartedSpace X (Leaf J t s)]

theorem maps_zero (ha : 0 < a) (hv : R.V = cylinder a 6) (he : e.target = ball 0 5) :
    MapsTo e e.source R.zeroDomain := by
  intro q hq
  have hh : e q ∈ ball 0 5 := he ▸ e.map_source hq
  change point 0 (e q) ∈ R.V
  rw [hv]
  exact ⟨by simpa using ha,by simpa using (mem_ball_zero_iff.mp hh).trans (by norm_num : (5:ℝ) < 6)⟩

theorem terminal_embedding (hs : MapsTo e e.source R.zeroDomain) :
    Topology.IsEmbedding (e.source.restrict (R.zeroLevel ∘ e)) := by
  let m : e.source → R.y.symm.source := fun q => ⟨point 0 (e q),hs q.property⟩
  have hi : Topology.IsEmbedding (e.source.restrict e) :=
    Topology.IsEmbedding.subtypeVal.comp e.toHomeomorphSourceTarget.isEmbedding
  have hc : Continuous m :=
    continuous_induced_rng.mpr (spacetime.continuous.comp (continuous_const.prodMk hi.continuous))
  have hl : Continuous (spacePart ∘ (Subtype.val : R.y.symm.source → Target)) :=
    spacetime.symm.continuous.snd.comp continuous_subtype_val
  have hm : Topology.IsEmbedding m := by
    apply Topology.IsEmbedding.of_comp hc hl
    have he : (spacePart ∘ (Subtype.val : R.y.symm.source → Target)) ∘ m = e.source.restrict e :=
      funext fun _ => Einstein.spacePart_point _ _
    rwa [he]
  exact Topology.IsEmbedding.subtypeVal.comp (R.y.symm.toHomeomorphSourceTarget.isEmbedding.comp hm)

end

theorem registration (hs : h.Smooth) (hz : h.Vacuum) (ht : c.val = T)
    (ha : 0 < a) (hv : R.V = cylinder a 6)
    (hc : e ∈ maximalAtlas S ∞ (Leaf J t c)) (he : e.target = ball 0 5)
    (h₁ : ∀ q ∈ e.source, inducedField S D₄ (R.zeroLevel ∘ e) R.g q =
      inducedField S I (inclusion J t c) g q)
    (h₂ : ∀ q ∈ e.source, inducedField S D₄ (R.zeroLevel ∘ e) R.k q = h.second c q) :
    ∃ d : Setting h c R, Nonempty (Registered d) ∧ d.Q₁ = closedCylinder (a/2) 4 ∧
      d.U₁ = cylinder (3*a/4) 5 ∧ d.Q₂ = closedCylinder (7*a/8) (11/2) ∧
      d.U = e.source ∧ d.base = terminalBase e ∧ d.ψ = R.zeroLevel ∘ e := by
  obtain ⟨hi,ho,hr,hout,χ,hχ,hχ₁,hχs⟩ := cylinders ha
  letI : SecondCountableTopology (Leaf J t c) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨hk,hu,_,_,κ,hκ,hκc,hκs,hκ₁⟩ := terminal_plateau he
  have hm := maps_zero ha hv he
  have hp := (IsManifold.mem_maximalAtlas_iff_contMDiffOn e).mp hc
  let d : Setting h c R := {
    top := ht
    smooth := hs
    vacuum := hz
    Q₁ := closedCylinder (a/2) 4
    Q₂ := closedCylinder (7*a/8) (11/2)
    U₁ := cylinder (3*a/4) 5
    compact₁ := cylinder_compact _ _
    compact₂ := cylinder_compact _ _
    open₁ := cylinder_open _ _
    inner := hi
    outer := ho.trans interior_subset
    chart := by rw [hv]; exact hr
    χ := χ
    χ_smooth := hχ
    χ_one := hχ₁
    χ_support := hχs
    out := point (2*a) 0
    outside := hout
    U := e.source
    openSet := e.open_source
    ψ := R.zeroLevel ∘ e
    embedding := terminal_embedding hm
    ψ_smooth := R.zeroLevel_smooth.comp hp.1 hm
    image := fun _ hq => R.zeroLevel_source (hm hq)
    zero := fun _ hq => R.zeroLevel_time (hm hq)
    first := h₁
    second := h₂
    base := terminalBase e
    compact := hk
    subset := hu
    κ := κ
    κ_smooth := hκ
    κ_compact := hκc
    κ_support := hκs
    κ_one := hκ₁ }
  exact ⟨d,d.register,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SmallGraph
end Curvature.Registration
