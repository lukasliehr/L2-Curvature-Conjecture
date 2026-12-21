import Curvature.Registration.Crossing.Containment.Flow
import Curvature.Registration.Identification
import Curvature.Registration.Crossing.Closure

/-!
# Transport on the branch and passage to the compact closure

Steps 1 and 2 of `sc:registration:crossing-cap`. A terminal identity
for the linear field propagates down each normal segment, because the
entire segment stays on the branch. All pointwise tensor data then
pass to the compact closure of its lower part.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration.Crossing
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
    {U₁ Q V : Set Einstein.X} {ψ : Model → M} {η : Model → ℝ}
    {L : ∀ p : M, TangentSpace I p →L[ℝ] Einstein.X}
    {D : Einstein.X → Einstein.X →L[ℝ] Einstein.X →L[ℝ] Einstein.X}
    {A : Einstein.X → Einstein.X}
    {R₀ Cb b T Γ C : ℝ}

variable (P : Physical I g J t F 0 T γ) (hs : P.Smooth)
    (hY : ContMDiff I B ∞ Y) (he : HasChartExtensions I B Y) (h₀ : FutureAxis G N₀ U₁)
    (hr : Radius R₀ Cb b T) (hC : C < Cb)
    (gr : Graph I g t Y G N₀ U₁ b T (radius R₀ Cb T) ψ η)
    (hb : Bounds I g t Y G N₀ Q Γ C ψ (graphDomain b T (radius R₀ Cb T)))
    (hG : Chart.IsMetricOn G V) (hV : U₁ ⊆ V) (heq : EqOn D (Chart.christoffel G) U₁)
    (hB : ContDiff ℝ ∞ D) (hbound : ∃ c : ℝ, ∀ y, ‖D y‖ ≤ c)
    (hline : ∀ x : N, ∀ u ∈ Ico 0 T, ∀ s ∈ Icc u T,
      Scalar.LineAt P.space.slab.metric.toSmoothMetric t (fun r => F (r,x))
        (fun r => Y (F (r,x))) (fun r => L (F (r,x))) A D (Icc u T) s)
    (htop : ∀ x : N, mvfderiv I Y (F (T,x)) = L (F (T,x)))

include P hs hY he h₀ hr hC gr hb hG hV heq hB hbound hline htop

theorem linear_on_branch {z : Model} (hz : z ∈ graphDomain b T (radius R₀ Cb T)) :
    mvfderiv I Y (ψ z) = L (ψ z) := by
  let a := P.param.label (ψ z)
  have hl := normal_line P hs hY he h₀ hr hC gr hb hz
  have he' : F (z.1,a) = ψ z := hl.1
  rw [← he']
  rcases hz.1.2.eq_or_lt with ht|ht
  · rw [ht]
    exact htop a
  have ht' : 0 ≤ z.1 := hr.lower.1.trans hz.1.1.le
  have hsub : Icc z.1 T ⊆ J.carrier := by rw [P.interval]; exact Icc_subset_Icc_left ht'
  refine Identification.identify_linear (x := a) P hs hG hV heq hB hbound ht hsub
    (hline a _ ⟨ht',ht⟩) (fun _ _ => Identification.smoothAt_of_extensions he _) ?_
    (htop a) _ (left_mem_Icc.mpr ht.le)
  intro r hrr
  obtain ⟨W,hw,hm⟩ := gr.registration
  have hh := hl.2 r (Ioo_subset_Icc_self hrr)
  have hmem : F (r,a) ∈ W := hh.2.1 ▸ hm hh.1
  exact ⟨(hw.atPoint _ hmem).mem,(hw.openSet.eventually_mem hmem).mono
    fun _ h => (hw.atPoint _ h).metric⟩

theorem containment (hL : Scalar.SmoothLinear I L) (hq : IsCompact Q)
    (hqu : Q ⊆ U₁) (hN : ContinuousOn N₀ Q) (hunit : ∀ y ∈ Q, G y (N₀ y) (N₀ y) = -1) :
    IsCompact (closure (lowerBranch b T (radius R₀ Cb T) ψ)) ∧
    (∀ z ∈ graphDomain b T (radius R₀ Cb T), ClosedData I g t Y L G N₀ U₁ Q Γ C (ψ z)) ∧
    ∀ p ∈ closure (lowerBranch b T (radius R₀ Cb T) ψ),
      ClosedData I g t Y L G N₀ U₁ Q Γ C p := by
  have hc (z) (hz : z ∈ graphDomain b T (radius R₀ Cb T)) :
      ClosedData I g t Y L G N₀ U₁ Q Γ C (ψ z) :=
    ⟨hb.image hz,gr.atPoint hz,(linear_on_branch P hs hY he h₀ hr hC gr hb
      hG hV heq hB hbound hline htop hz).symm,hb.lapse z hz,hb.tilt z hz,hb.speed z hz⟩
  refine ⟨lower_compact P hs hY he h₀ hr hC gr hb,hc,
    ClosedData.close P hY hL hq hqu (hG.smooth.continuousOn.mono (hqu.trans hV)) hN hunit ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hc z hz.1

end Curvature.Registration.Crossing
