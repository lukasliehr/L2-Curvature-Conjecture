import Curvature.Optical.Cut.Basic
import Curvature.Initial.LevelData.Embedded

/-!
# Restriction of the Levi-Civita connection along the two inclusions

For `st:fd109-2:screen-frame` the cut lies first in the spatial slice
and then in spacetime. The derivative of a lifted tangent field paired
with another tangent vector agrees with the induced derivative, for
either sign of the intervening unit normal.
-/

open Filter Module Set IsManifold Manifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open Hypersurface
open Hypersurface.Embedded (lifted)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "S" => 𝓘(ℝ,E)

namespace ScreenEmbedding

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    {j : M → N} {g : BilinearField 𝓘(ℝ,F) N} {p : M}
    {T : ∀ p : M, TangentSpace 𝓘(ℝ,F) (j p)} {ε : ℝ}
    (h : Embedded (E := E) g j T ε)

local notation "J" => 𝓘(ℝ,F)

include h in
theorem extend {Y : TangentField E M} (hY : ContMDiffAt S (S).tangent ∞ (T% Y) p) :
    ∃ Z : TangentField F N, ContMDiffAt J (J).tangent ∞ (T% Z) (j p) ∧
      ∀ᶠ r in 𝓝 p, lifted j Y r = Z (j r) := by
  obtain ⟨B,hp⟩ := adapted_at h.embedding p
  apply B.local_extension hp
  have he : B.coords (lifted j Y) =ᶠ[𝓝 (B.χ p)] B.L ∘ Atlas.vectorCoords B.χ Y :=
    (B.χ.open_target.eventually_mem (B.χ.map_source hp)).mono fun _ hz => h.lifted_coords B Y hz
  have hy := (Atlas.vectorCoords_regularAt_iff B.hχ hp (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).mpr hY
  exact (B.L.contDiff.contDiffAt.comp (B.χ p) hy).congr_of_eventuallyEq he

theorem pair {Y : TangentField E M} {Z : TangentField F N}
    (hY : ContMDiffAt S (S).tangent ∞ (T% Y) p)
    (hZ : MDifferentiableAt J (J).tangent (T% Z) (j p))
    (he : ∀ᶠ r in 𝓝 p, lifted j Y r = Z (j r)) (v w : TangentSpace S p) :
    g (j p) (h.ambient.vectorDerivative Z (j p) (mfderiv S J j p v)) (mfderiv S J j p w) =
      inducedField S J j g p (h.induced.vectorDerivative Y p v) w := by
  have hd := h.tangent_derivative hY v
  have hv := derivativeAlong_extension (Y := lifted j Y) h.ambient
    (h.embedding.contMDiff.mdifferentiable (by simp) p) hZ he v
  rw [← hv,hd,map_sub,sub_apply,map_smul,smul_apply,h.normal,smul_zero,sub_zero]
  rfl

theorem pair_metric {k : BilinearField S M} (hk : SmoothMetric S k)
    (hm : inducedField S J j g = k) {Y : TangentField E M} {Z : TangentField F N}
    (hY : ContMDiffAt S (S).tangent ∞ (T% Y) p)
    (hZ : MDifferentiableAt J (J).tangent (T% Z) (j p))
    (he : ∀ᶠ r in 𝓝 p, lifted j Y r = Z (j r)) (v w : TangentSpace S p) :
    g (j p) (h.ambient.vectorDerivative Z (j p) (mfderiv S J j p v)) (mfderiv S J j p w) =
      k p (hk.vectorDerivative Y p v) w := by
  subst k
  exact pair h hY hZ he v w

end ScreenEmbedding

namespace CutLevel

variable (C : CutLevel E M) {c : ℝ}

theorem levelData : Initial.LocalLevels.Data C.h C.W C.u := by
  refine ⟨C.dimension,C.metric,C.isOpen,C.u_smooth,fun x hx he => ?_⟩
  obtain ⟨v,hv⟩ := C.regular hx 1
  rw [he,zero_apply] at hv
  exact zero_ne_one hv

theorem spatial_embedding (c : ℝ) :
    letI := (C.embedded c).charted
    Hypersurface.Embedded (E := Plane) C.h (Subtype.val : C.level c → M)
      (fun q => Initial.LocalLevels.normal C.h C.u q.val) (1 : ℝ) :=
  C.levelData.hypersurface c

theorem extension (q : C.level c) :
    letI := (C.embedded c).charted
    letI := (C.embedded c).manifold
    ∀ Y : Curvature.TangentField Plane (C.level c),
      ContMDiffAt 𝓘(ℝ,Plane) (𝓘(ℝ,Plane)).tangent ∞ (T% Y) q →
      ∃ Z : Curvature.TangentField E M, ContMDiffAt S (S).tangent ∞ (T% Z) q.val ∧
        ∀ᶠ r in 𝓝 q, C.inclusion r (Y r) = Z r.val := by
  letI := (C.embedded c).charted
  letI := (C.embedded c).manifold
  intro Y hY
  exact ScreenEmbedding.extend (C.spatial_embedding c) (Y := Y) (p := q) hY

theorem connection_pair (q : C.level c) :
    letI := (C.embedded c).charted
    letI := (C.embedded c).manifold
    ∀ Y : Curvature.TangentField Plane (C.level c),
      ContMDiffAt 𝓘(ℝ,Plane) (𝓘(ℝ,Plane)).tangent ∞ (T% Y) q →
      ∀ Z : Curvature.TangentField E M, MDifferentiableAt S (S).tangent (T% Z) q.val →
      (∀ᶠ r in 𝓝 q, C.inclusion r (Y r) = Z r.val) →
      ∀ (X : C.TangentField c) (w : C.tangent q),
        C.h q.val (C.metric.vectorDerivative Z q.val (C.inclusion q (X q))) (C.inclusion q w) =
          C.γ c q (C.connection X Y q) w := by
  letI := (C.embedded c).charted
  letI := (C.embedded c).manifold
  intro Y hY Z hZ he X w
  exact ScreenEmbedding.pair (C.spatial_embedding c) (Y := Y) (p := q)
    (Z := Z) hY hZ he (X q) w

end CutLevel
end Curvature.Optical
