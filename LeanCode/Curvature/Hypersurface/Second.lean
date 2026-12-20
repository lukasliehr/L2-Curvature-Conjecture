import Curvature.Hypersurface.Along
import Curvature.Hypersurface.Momentum

/-!
# Second fundamental form and connection splitting on the manifold

The normal derivative is taken with the ambient connection. The tangent
derivative is the one attached to the actual induced metric. Both formulas
are pulled back from adapted charts using their tangent equivalences.
-/

open Filter Module Set IsManifold Manifold Bundle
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

/-- The signed form with the normal specified by the hypersurface data. -/
def form : BilinearField I M := signedForm I J h.ambient j T ε

def shape (p : M) : Module.End ℝ (TangentSpace I p) :=
  (h.induced.toSmoothMetric.flat p).symm.toLinearMap.comp (h.form p).toBilinForm

theorem shape_lower (p : M) (u v : TangentSpace I p) :
    inducedField I J j g p (h.shape p u) v = h.form p u v :=
  h.induced.toSmoothMetric.sharp_apply ((h.form p).toBilinForm u) v

theorem normalD_inChart (A : Adapted E F j) (hp : p ∈ A.χ.source)
    (u : TangentSpace I p) :
    differential A.hψ (A.maps hp) (derivativeAlong I J h.ambient j T p u) =
      (h.slice A).normalD (A.χ p) (differential A.hχ hp u) :=
  A.derivativeAlong_inChart h.ambient h.embedding hp
    ((h.smooth A).contDiffAt (A.χ.open_target.mem_nhds (A.χ.map_source hp))) u

theorem form_inChart (A : Adapted E F j) (hp : p ∈ A.χ.source)
    (u v : TangentSpace I p) :
    h.form p u v =
      (h.slice A).b (A.χ p) (differential A.hχ hp u) (differential A.hχ hp v) := by
  rw [form, signedForm_apply, Slice.b_apply, ← h.normalD_inChart A hp]
  change _ = ε * coefficients A.ψ g (A.L (A.χ p))
    (differential A.hψ (A.maps hp) _) (A.L (differential A.hχ hp v))
  rw [← A.coord p hp, ← A.differential_map h.embedding hp v,
    coefficients_apply A.hψ (A.maps hp), ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

theorem form_coefficients (A : Adapted E F j) :
    EqOn (coefficients A.χ h.form) (h.slice A).b A.χ.target := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := A.χ.surjOn hx
  ext u v
  rw [coefficients_apply A.hχ hp, h.form_inChart A hp, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

theorem form_smooth {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (coefficients χ h.form) χ.target := by
  apply χ.open_target.contDiffOn_iff.mpr
  intro x hx
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hx
  obtain ⟨A, hA⟩ := adapted_at h.embedding p
  apply coefficients_change hχ hp A.hχ hA
  exact ((h.slice A).smooth_b.congr (h.form_coefficients A)).contDiffAt
    (A.χ.open_target.mem_nhds (A.χ.map_source hA))

theorem form_symm (p : M) (u v : TangentSpace I p) : h.form p u v = h.form p v u := by
  obtain ⟨A, hp⟩ := adapted_at h.embedding p
  rw [h.form_inChart A hp, h.form_inChart A hp, (h.slice A).b_symm (A.χ.map_source hp)]

theorem shape_inChart (A : Adapted E F j) (hp : p ∈ A.χ.source) (u : TangentSpace I p) :
    differential A.hχ hp (h.shape p u) =
      (h.slice A).shape (A.χ p) (differential A.hχ hp u) := by
  apply ((h.slice A).metric.invertible _ (A.χ.map_source hp)).injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (differential A.hχ hp).surjective w
  rw [(h.slice A).shape_lower (A.χ.map_source hp), ← h.form_inChart A hp]
  change coefficients A.χ (inducedField I J j g) (A.χ p) _ _ = _
  rw [coefficients_apply A.hχ hp, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, h.shape_lower]

/-- Covariant derivative of the normal, with either unit sign. -/
theorem normal_derivative (p : M) (u : TangentSpace I p) :
    derivativeAlong I J h.ambient j T p u = ε • mfderiv I J j p (h.shape p u) := by
  obtain ⟨A, hp⟩ := adapted_at h.embedding p
  apply (differential A.hψ (A.maps hp)).injective
  rw [h.normalD_inChart A hp, map_smul, A.differential_map h.embedding hp,
    h.shape_inChart A hp, (h.slice A).split_normal (A.χ.map_source hp)]
  rfl

/-- A tangent field pushed into the ambient bundle along the inclusion. -/
def lifted (j : M → N) (Y : TangentField E M) (p : M) : TangentSpace J (j p) :=
  mfderiv I J j p (Y p)

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
include h in
theorem lifted_coords (A : Adapted E F j) (Y : TangentField E M) :
    EqOn (A.coords (lifted j Y)) (A.L ∘ vectorCoords A.χ Y) A.χ.target := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := A.χ.surjOn hx
  rw [A.coords_apply hp, Function.comp_apply, vectorCoords_apply A.hχ hp, lifted,
    A.differential_map h.embedding hp]

/-- The ambient derivative of any smooth tangent field decomposes into
the intrinsic Levi-Civita derivative and the signed second form. -/
theorem tangent_derivative {Y : TangentField E M} (hY : ContMDiffAt I (I).tangent ∞ (T% Y) p)
    (u : TangentSpace I p) :
    derivativeAlong I J h.ambient j (lifted j Y) p u =
      mfderiv I J j p (h.induced.toSmoothMetric.vectorDerivative Y p u) -
        h.form p u (Y p) • T p := by
  obtain ⟨A, hp⟩ := adapted_at h.embedding p
  have he : A.coords (lifted j Y) =ᶠ[𝓝 (A.χ p)] A.L ∘ vectorCoords A.χ Y :=
    (A.χ.open_target.eventually_mem (A.χ.map_source hp)).mono fun _ hz => h.lifted_coords A Y hz
  have hy := (vectorCoords_regularAt_iff A.hχ hp (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).mpr hY
  have hc := (A.L.contDiff.contDiffAt.comp (A.χ p) hy).congr_of_eventuallyEq he
  apply (differential A.hψ (A.maps hp)).injective
  rw [A.derivativeAlong_inChart h.ambient h.embedding hp hc, he.fderiv_eq (𝕜 := ℝ),
    he.eq_of_nhds, map_sub, map_smul, A.differential_map h.embedding hp,
    h.induced.toSmoothMetric.vectorDerivative_inChart A.hχ hp (hY.mdifferentiableAt (by simp)),
    h.form_inChart A hp, ← A.coords_apply hp T, ← vectorCoords_apply A.hχ hp Y]
  exact (h.slice A).split_tangent (A.χ.map_source hp) (hy.differentiableAt (by simp))
    (differential A.hχ hp u)

end Curvature.Hypersurface.Embedded
