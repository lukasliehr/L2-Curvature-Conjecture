import Curvature.Registration.Scalar.Flow.Basic
import Curvature.Geometry.NormalLapse.Differential

/-!
# Product frames along a physical clock line

Proposition 32.4. Use the actual clock velocity and differential of
the slice map. In every ambient chart this frame is the differential
of any of the open product representatives, also at both time faces.

See `sc:registration:scalar-existence`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Scalar

open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M} {χ : OpenPartialHomeomorph N X} {s : ℝ} {x : N}

def frame (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ)
    (F : ℝ × N → M) (χ : OpenPartialHomeomorph N X) (s : ℝ) (x : N) :
    Domain →L[ℝ] TangentSpace I (F (s,x)) :=
  (ContinuousLinearMap.fst ℝ ℝ X).smulRight (normalVelocity I g t (F (s,x))) +
  ((mfderiv S I (fun y => F (s,y)) x).comp
    (mfderiv S S χ.symm (χ x))).comp (ContinuousLinearMap.snd ℝ ℝ X)

theorem frame_apply (a : ℝ) (u : X) :
    frame I g t F χ s x (a,u) = a • normalVelocity I g t (F (s,x)) +
      mfderiv S I (fun y => F (s,y)) x (mfderiv S S χ.symm (χ x) u) := rfl

theorem frame_time :
    frame I g t F χ s x (1,0) = normalVelocity I g t (F (s,x)) := by
  erw [frame_apply,one_smul,map_zero,map_zero,add_zero]

theorem frame_space (u : X) :
    frame I g t F χ s x (0,u) =
      mfderiv S I (fun y => F (s,y)) x (mfderiv S S χ.symm (χ x) u) := by
  rw [frame_apply,zero_smul,zero_add]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    (P : NormalLapse.Product (V := X) I g J t F)

include P

theorem frame_chart (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) {a : M} (R : NormalLapse.Rep I J F χ a) (hr : (s,χ x) ∈ R.D) :
    (chartD I a (F (s,x))).comp (frame I g t F χ s x) = fderiv ℝ R.f (s,χ x) := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨b,u⟩ := v
  have he : (b,u) = b • NormalFoliation.time X + NormalFoliation.space u := by
    simp [NormalFoliation.time,NormalFoliation.space,Prod.smul_mk,Prod.mk_add_mk]
  erw [ContinuousLinearMap.comp_apply,frame_apply,map_add,map_smul,
    ← R.time_deriv P hs hx hr,← Atlas.differential_symm_apply hχ hx,
    ← R.space_deriv P hχ hs hx hr,he,map_add,map_smul]

theorem frame_invertible (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) : (frame I g t F χ s x).IsInvertible := by
  let a := F (s,x)
  have ha := mem_extChartAt_source (I := I) a
  obtain ⟨R,hr⟩ := P.chart χ hχ s hs x hx a ha
  obtain ⟨e,he⟩ := chartD_invertible I ha
  obtain ⟨d,hd⟩ := R.invertible (s,χ x) ⟨⟨hs,χ.map_source hx⟩,hr⟩
  have h := frame_chart P hχ hs hx R hr
  refine ⟨d.trans e.symm,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  apply e.injective
  change e (e.symm (d v)) = e (frame I g t F χ s x v)
  rw [e.apply_symm_apply]
  have hv := DFunLike.congr_fun h v
  rw [ContinuousLinearMap.comp_apply] at hv
  change d.toContinuousLinearMap v = e.toContinuousLinearMap (frame I g t F χ s x v)
  rw [he,hd]
  exact hv.symm

end Curvature.Registration.Scalar
