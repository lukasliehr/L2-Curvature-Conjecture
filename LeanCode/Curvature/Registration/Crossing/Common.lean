import Curvature.Registration.Crossing.Common.Basic
import Curvature.Registration.Crossing.Containment.Basic

/-!
# The common inverse in a physical registration setting

For step 3 of `sc:registration:crossing-cap`, apply the compact inverse
construction to the lift of the entire closed ball, including its rim.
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

theorem Physical.common_inverse (P : Physical I g J t F 0 T γ) (hs : P.Smooth)
    (hY : ContMDiff I B ∞ Y) (h₀ : FutureAxis G N₀ U₁) (hu : IsOpen U₁)
    (hg : Graph I g t Y G N₀ U₁ b T (radius R₀ Cb T) ψ η)
    (hR : Radius R₀ Cb b T) (hb : 0 < b)
    (h : Crossing.Extension t Y b T (radius R₀ Cb T) ψ η ψ' η')
    (hcap : ∀ x ∈ closedBall (0:X) (radius R₀ Cb T b), R1At I g t Y G N₀ U₁ (ψ' (b,x)))
    (hw : IsOpen W) (hsub : ∀ x ∈ closedBall (0:X) (radius R₀ Cb T b), ψ' (b,x) ∈ W) :
    ∃ e, CommonInverse I t Y U₁ b T (radius R₀ Cb T) ψ (fun x => ψ' (b,x)) W e := by
  refine Registration.common_inverse hR.lower.2 hR.continuous.continuousAt hR.positive
    (coordinates_smooth hs.1.clock hY) hY hu hw h.cap_continuous ?_
    (h.limit 0 (mem_closedBall_self hR.positive.le)) hg.continuous hg.toSectionOn.left
  intro x hx
  have hp := hcap x hx
  have hm := Crossing.edge_mem (T := T) hx
  refine ⟨hsub x hx,?_,h.cap_left hx,hp.mem,?_,P.coordinates_invertible hY h₀ hp,hp.invertible⟩
  · rw [P.space.slab.interior,h.time _ hm,P.interval,interior_Icc]
    exact ⟨hb,hR.lower.2⟩
  · rw [h.value _ hm,Einstein.point_time]
    exact h.negative x hx

end Curvature.Registration
