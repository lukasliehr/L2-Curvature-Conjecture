import Curvature.Geometry.OpticalBasic

/-!
# Signed trace in the time-normal-screen splitting

For `st:fd010-2:curvature-trace`, split the identity into
rank-one maps. This also applies to the generator divergence,
without a symmetry hypothesis on the endomorphism.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Screen.Valid

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]
  {s : Screen V} (h : s.Valid) {e : Basis ι ℝ s.plane} (he : Observer.OrthoFrame s.gamma e)

include h he

theorem resolve (x : V) :
    x = -(s.flat s.T x • s.T) + s.flat s.N x • s.N +
      ∑ i, s.flat (e i) x • (e i).val := by
  have hc (i : ι) : e.repr (h.project x) i = s.flat (e i) x := by
    rw [← he.coord,s.gamma_apply,h.project_coe,s.proj_pair,h.symm]
  have hs := congrArg s.plane.subtype (e.sum_repr (h.project x))
  simp only [map_sum,map_smul,hc] at hs
  change (∑ i, s.flat (e i) x • (e i).val) = s.proj x at hs
  rw [hs,s.proj_apply]
  abel

variable [FiniteDimensional ℝ V]

theorem signed_trace (B : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V B = -s.flat (B s.T) s.T + s.flat (B s.N) s.N +
      ∑ i, s.flat (B (e i)) (e i) := by
  let L : V → (V →ₗ[ℝ] V) := fun y => ((s.flat y).comp B).smulRight y
  have hh : B = -L s.T + L s.N + ∑ i, L (e i) := by
    apply LinearMap.ext
    intro x
    simp only [L,LinearMap.add_apply,LinearMap.neg_apply,LinearMap.sum_apply,
      LinearMap.smulRight_apply,LinearMap.comp_apply]
    exact h.resolve he (B x)
  have ht (x : V) : LinearMap.trace ℝ V (L x) = s.flat (B x) x := by
    unfold L
    rw [LinearMap.trace_smulRight,LinearMap.comp_apply,h.symm]
  exact (congrArg (LinearMap.trace ℝ V) hh).trans (by
    simp only [map_add,map_neg,map_sum,ht])

end Curvature.Optical.Screen.Valid

namespace Curvature.Optical.Phase
open NormalFoliation

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ}
    {a : Data (E := E) I M} {U : Set (I × M)}
    (f : Phase a U) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)

theorem signed_trace (hp : p ∈ U) {e : Basis ι ℝ (f.screen.fibre p).plane}
    (he : Observer.OrthoFrame (f.screen.fibre p).gamma e)
    (B : TangentSpace A p →ₗ[ℝ] TangentSpace A p) :
    LinearMap.trace ℝ _ B =
      -a.metric p (B (a.T p)) (a.T p) + a.metric p (B (f.N p)) (f.N p) +
      ∑ i, a.metric p (B (e i).val) (e i).val := by
  letI := tangent_finite A p
  exact (f.screen.validAt hp).signed_trace he B

end Curvature.Optical.Phase
