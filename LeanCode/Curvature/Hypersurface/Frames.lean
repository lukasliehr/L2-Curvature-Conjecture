import Curvature.Hypersurface.Codazzi

/-!
# Frame identities for the embedded second form

Traces and squared lengths are independent of the chosen tangent frame.
The derivative of the mean is the manifold differential. In particular
the contracted Codazzi relation retains the derivative of the mean even
when the hypersurface is not maximal.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Hypersurface.Embedded

open Chart Atlas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {j : M → N} {g : BilinearField 𝓘(ℝ, F) N} {p : M}
    {T : ∀ p : M, TangentSpace 𝓘(ℝ, F) (j p)} {ε : ℝ}
    (h : Embedded (E := E) g j T ε)

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (he : Observer.OrthoFrame (inducedField 𝓘(ℝ, E) 𝓘(ℝ, F) j g p).toBilinForm e)

omit [Fintype ι] in
include he in
theorem frame_inChart (A : Adapted E F j) (hp : p ∈ A.χ.source) :
    let b := e.map (differential A.hχ hp).toLinearEquiv
    ∀ i j, (h.slice A).h (A.χ p) (b i) (b j) = if i = j then 1 else 0 := by
  intro b i l
  change coefficients A.χ (inducedField I J j g) (A.χ p)
    (differential A.hχ hp (e i)) (differential A.hχ hp (e l)) = _
  rw [coefficients_apply A.hχ hp, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  exact he i l

include he in
theorem electric_trace : (∑ i, h.electric p (e i) (e i)) =
    h.ambient.ricciValue (j p) (T p) (T p) := by
  obtain ⟨A, hp⟩ := adapted_at h.embedding p
  rw [(traces_inChart h.ambient A.hψ (A.maps hp)).1, ← A.coords_apply hp T, A.coord p hp]
  simp only [h.electric_inChart A hp]
  exact (h.slice A).electric_trace (A.χ.map_source hp) (e.map (differential A.hχ hp).toLinearEquiv) (h.frame_inChart e he A hp)

include he in
theorem mean_eq_sum : h.mean p = ∑ i, h.form p (e i) (e i) := by
  obtain ⟨A, hp⟩ := adapted_at h.embedding p
  rw [h.mean_inChart A hp]
  simp only [h.form_inChart A hp]
  exact (h.slice A).mean_eq_sum (A.χ.map_source hp) (e.map (differential A.hχ hp).toLinearEquiv) (h.frame_inChart e he A hp)

include he in
theorem normSq_eq_sum : h.normSq p = ∑ i, ∑ l, h.form p (e i) (e l) ^ 2 := by
  obtain ⟨A, hp⟩ := adapted_at h.embedding p
  rw [h.normSq_inChart A hp]
  simp only [h.form_inChart A hp]
  exact (h.slice A).normSq_eq_sum (A.χ.map_source hp) (e.map (differential A.hχ hp).toLinearEquiv) (h.frame_inChart e he A hp)
    ((h.slice A).b_symm (A.χ.map_source hp))

theorem dmean_inChart (A : Adapted E F j) (hp : p ∈ A.χ.source)
    (v : TangentSpace I p) :
    mvfderiv I h.mean p v = fderiv ℝ (h.slice A).mean (A.χ p) (differential A.hχ hp v) := by
  have he : h.mean =ᶠ[𝓝 p] (h.slice A).mean ∘ A.χ :=
    (A.χ.open_source.eventually_mem hp).mono fun _ hq => h.mean_inChart A hq
  have hd := ((h.slice A).smooth_mean.contDiffAt
    (A.χ.open_target.mem_nhds (A.χ.map_source hp))).differentiableAt (by simp)
  have hc := (contMDiffAt_of_mem_maximalAtlas A.hχ hp).mdifferentiableAt (by simp)
  have hh := he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ, ℝ))
  rw [mfderiv_comp _ hd.mdifferentiableAt hc, mfderiv_eq_fderiv] at hh
  exact DFunLike.congr_fun hh v

include he in
theorem dmean_eq_sum (v : TangentSpace I p) :
    mvfderiv I h.mean p v = ∑ i, h.derivative p v (e i) (e i) := by
  obtain ⟨A, hp⟩ := adapted_at h.embedding p
  rw [h.dmean_inChart A hp]
  simp only [h.derivative_inChart A hp]
  exact (h.slice A).dmean_eq_sum (A.χ.map_source hp) (e.map (differential A.hχ hp).toLinearEquiv) (h.frame_inChart e he A hp) _

/-- Intrinsic divergence, contracting the derivative and first tensor slot. -/
def divergence (p : M) (v : TangentSpace I p) : ℝ :=
  let b := (h.induced.exists_ortho p).choose
  ∑ i, h.derivative p (b i) (b i) v

theorem divergence_inChart (A : Adapted E F j) (hp : p ∈ A.χ.source)
    (v : TangentSpace I p) :
    h.divergence p v = (h.slice A).divergence (A.χ p) (differential A.hχ hp v) := by
  let b := (h.induced.exists_ortho p).choose
  have hb : Observer.OrthoFrame (inducedField I J j g p).toBilinForm b :=
    (h.induced.exists_ortho p).choose_spec
  change (∑ i, h.derivative p (b i) (b i) v) = _
  simp only [h.derivative_inChart A hp]
  exact ((h.slice A).divergence_eq_sum (A.χ.map_source hp) (b.map (differential A.hχ hp).toLinearEquiv) (h.frame_inChart b hb A hp) _).symm

include he in
theorem divergence_eq_sum (v : TangentSpace I p) :
    h.divergence p v = ∑ i, h.derivative p (e i) (e i) v := by
  obtain ⟨A, hp⟩ := adapted_at h.embedding p
  rw [h.divergence_inChart A hp]
  simp only [h.derivative_inChart A hp]
  exact (h.slice A).divergence_eq_sum (A.χ.map_source hp) (e.map (differential A.hχ hp).toLinearEquiv) (h.frame_inChart e he A hp) _

/-- Contracted Codazzi for either sign of the unit normal. -/
theorem momentum (p : M) (v : TangentSpace I p) :
    h.divergence p v - mvfderiv I h.mean p v =
      ε * h.ambient.ricciValue (j p) (T p) (mfderiv I J j p v) := by
  obtain ⟨A, hp⟩ := adapted_at h.embedding p
  obtain ⟨b, hb⟩ := h.induced.exists_ortho p
  rw [h.divergence_inChart A hp, h.dmean_inChart A hp,
    (traces_inChart h.ambient A.hψ (A.maps hp)).1, ← A.coords_apply hp T,
    A.differential_map h.embedding hp, A.coord p hp]
  exact (h.slice A).momentum (A.χ.map_source hp) (b.map (differential A.hχ hp).toLinearEquiv) (h.frame_inChart b hb A hp) _

end Curvature.Hypersurface.Embedded
