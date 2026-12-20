import Curvature.DivCurl.Components.Current
import Curvature.DivCurl.Extension

/-!
# Curvature identities on the original hypersurface

Lemma 135.8, `st:weighted-divcurl:components`. The open metric extension
and the actual spacetime are only compared at the original point.
The maximality calculation uses the second form on the spatial patch.
-/

open Module Filter Set
open scoped Topology Manifold ContDiff

noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o) {p : M}


/-- The component equations hold in each spatial frame, including on
a slice contained in a face of spacetime. -/
theorem components (b : Frame h.spatial p) :
    ComponentEquations (h.ambientArray b) (curvature h.spatial b) (ricci h.spatial b)
      (h.kBlock b) (h.dkArray b) (h.spatial.scalar p) ∧ (h.kBlock b).IsSymm := by
  obtain ⟨s, hx, hε, hm, hb, hR, hvac⟩ := h.local_slice b
  exact h.local_components b s hx hε hm hb hR hvac

/-- All conclusions of Lemma 135.8 in the observer frame, with the
original geometric scalar lengths. -/
theorem maximal_vacuum_components (b : Frame h.spatial p) :
    let R := h.ambientArray b
    let B := h.kBlock b
    let E₀ := ricci h.spatial b - square B
    let C := codazzi (h.dkArray b)
    (∀ l, divergence (h.dkArray b) l = 0) ∧ h.spatial.scalar p = h.kLength p ^ 2 ∧
    (∀ j l : Spatial, R 0 j.succ 0 l.succ = E₀ j l) ∧
    (∀ i j l : Spatial, R i.succ j.succ l.succ 0 = -C i j l) ∧
    (∀ i j a l : Spatial, R i.succ j.succ a.succ l.succ =
      curvature h.spatial b i j a l + B i a * B j l - B i l * B j a) ∧
    h.ambientLength p ^ 2 = 4 * blockNorm E₀ ^ 2 + 4 * threeNorm C ^ 2 +
      spatialNorm (spatialBlock R) ^ 2 ∧
    blockNorm E₀ ≤ h.ambientLength p ∧ threeNorm C ≤ h.ambientLength p :=
  h.component_conclusions b (h.components b).1

theorem divergence_zero (b : Frame h.spatial p) (l : Spatial) :
    ∑ i, h.dkArray b i i l = 0 :=
  (h.components b).1.divergence l

theorem scalar_eq_kLength_sq (p : M) : h.spatial.scalar p = h.kLength p ^ 2 := by
  obtain ⟨b⟩ := frame_nonempty h.spatial h.spatial_dim p
  rw [h.kLength_frame b]
  exact (h.components b).1.scalar

/-- Algebraic step of `lem:divcurl:spacetime` before applying the second
covariant derivative identities. -/
theorem current_divergence_bound (b : Frame h.spatial p)
    (hW : ∀ i j l, h.ddkArray b i j i l - h.ddkArray b j i i l =
      -(∑ a, curvature h.spatial b i j a i * h.kBlock b a l) -
        ∑ a, curvature h.spatial b i j a l * h.kBlock b i a)
    (hdiv : ∀ j l, ∑ i, h.ddkArray b j i i l = 0) (a : ℝ)
    (ha : a = ∑ i, ∑ j, ∑ l, (h.dkArray b i j l * h.dkArray b j i l +
      h.kBlock b j l * h.ddkArray b i j i l)) :
    h.dkLength p ^ 2 + 1 / 2 * h.kLength p ^ 4 ≤
      a + 5 / 8 * h.ambientLength p ^ 2 :=
  h.current_divergence_bound_of_components b (h.components b).1 (h.components b).2
    hW hdiv a ha

end Curvature.DivCurl.MaximalVacuum

