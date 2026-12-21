import Curvature.Registration.Crossing.Closure.Basic

/-!
# Closing the tensor equations and the observer bound

At a limit point of the branch the pullback equality forces injectivity,
hence invertibility since the dimensions agree. The reference metric and
normal need only be continuous on the compact target set.

See `sc:registration:crossing-cap`.
-/

open Filter Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf Model)

local notation "S" => 𝓘(ℝ,X)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {Y : M → Einstein.X}
    {L : ∀ p : M, TangentSpace I p →L[ℝ] Einstein.X}
    {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ Q : Set Einstein.X} {p a : M} {Γ C : ℝ} {D : Set M}

namespace ClosedData

variable [IsManifold I ∞ M]

theorem close_linear (hY : ContMDiff I B ∞ Y) (hL : Scalar.SmoothLinear I L)
    (hD : ∀ q ∈ D, L q = mvfderiv I Y q) (hp : p ∈ closure D) : L p = mvfderiv I Y p := by
  letI := mem_closure_iff_nhdsWithin_neBot.mp hp
  apply ContinuousLinearMap.ext
  intro v
  have he := tendsto_nhds_unique_of_eventuallyEq
    ((field_linear hL v).continuousWithinAt (s := D)).tendsto
    (field_derivative hY v).continuousWithinAt.tendsto (by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact DFunLike.congr_fun (hD q hq) _)
  simpa only [field_self] using he

variable [FiniteDimensional ℝ E]

theorem close_metric (hg : SmoothMetric I g) (hY : ContMDiff I B ∞ Y)
    (hG : ContinuousWithinAt (G ∘ Y) D p)
    (hD : ∀ q ∈ D, ∀ v w, g q v w = G (Y q) (mvfderiv I Y q v) (mvfderiv I Y q w))
    (hp : p ∈ closure D) (v w : TangentSpace I p) :
    g p v w = G (Y p) (mvfderiv I Y p v) (mvfderiv I Y p w) := by
  letI := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hc := (hG.clm_apply (field_derivative hY v).continuousWithinAt).clm_apply
    (field_derivative hY w).continuousWithinAt
  have he := tendsto_nhds_unique_of_eventuallyEq
    (field_pair hg v w).continuousWithinAt.tendsto hc.tendsto (by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact hD q hq _ _)
  simpa only [field_self,Function.comp_apply] using he

theorem invertible_of_metric (hg : SmoothMetric I g) (hd : finrank ℝ E = 4)
    (hm : ∀ v w, g p v w = G (Y p) (mvfderiv I Y p v) (mvfderiv I Y p w)) :
    (mvfderiv I Y p).IsInvertible := by
  have hi : Function.Injective (mvfderiv I Y p) := by
    intro v w he
    apply hg.nondegenerate p
    apply ContinuousLinearMap.ext
    intro u
    rw [hm,hm,he]
  letI := tangent_finite I p
  letI : T2Space (TangentSpace I p) := inferInstanceAs (T2Space E)
  have he : finrank ℝ (TangentSpace I p) = finrank ℝ Einstein.X := by
    simp [tangent_finrank,hd,Einstein.X]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mvfderiv I Y p).toLinearMap) he).mp hi
  exact ⟨(LinearEquiv.ofBijective (mvfderiv I Y p).toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

end ClosedData

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {F : ℝ × N → M} {b T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F b T γ)

namespace Physical

include h in
theorem pushedNormal_continuous (hY : ContMDiff I B ∞ Y) :
    Continuous (pushedNormal I g t Y) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  have hq := mem_extChartAt_source (I := I) q
  have hn := (h.space.slab.normal_continuous q).continuousAt (extChartAt_source_mem_nhds' hq)
  apply ((ClosedData.differential_continuous hY hq).clm_apply hn).congr
  filter_upwards [extChartAt_source_mem_nhds' hq] with y hy
  rw [ContinuousLinearMap.comp_apply,(chartD_invertible I hy).inverse_apply_self]
  rfl

include h in
theorem tilt_continuousWithinAt (hY : ContMDiff I B ∞ Y)
    (hG : ContinuousWithinAt (G ∘ Y) D p) (hN : ContinuousWithinAt (N₀ ∘ Y) D p) :
    ContinuousWithinAt (Registration.tilt I g t Y G N₀) D p :=
  ((hG.clm_apply (h.pushedNormal_continuous hY).continuousWithinAt).clm_apply hN).neg

end Physical
end Curvature.Registration
