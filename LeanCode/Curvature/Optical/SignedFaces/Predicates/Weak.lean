import Curvature.Atoms.WeakRegular
import Curvature.Optical.SignedFaces.Predicates.Slices

/-!
# The weak regularity test for one face of a fixed phase

The Sobolev inequality of (H2) in `st:bobo6:setting` for a face with the image of a level set of a
fixed signed optical phase. Its constant is the one of the fixed trace theorem and does not involve
the derivative bound of (H1). This is a part of `st:fd149-2:predicates`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Atoms.Face

open Harmonic (X)
open Temporal (Leaf inclusion)
open Angular (Sphere planeAt)
open Optical (FixedPhase)
open Optical.FixedPhase (traceConstant)

local notation "A" => 𝓡∂ 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N] {Φ : ℝ × N → M}
    {σ : ℝ} {φ : M × Sphere → ℝ} {K : ℝ}
    (h : FixedPhase (V := X) A g J t (Leaf J t) (inclusion J t) o Φ σ φ a b K)
    (H : Face g J t b) (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) {v : ℝ}
    (hr : range H.j = {p | t p ∈ Icc H.birth.val b ∧ φ (p,θ) = v}) (S₁ S₂ : ℝ)

include h θ e hr
omit [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] in
/-- The Sobolev inequality (H2) with the constant of the fixed traces. -/
theorem sobolev_condition {f : H.carrier → ℝ} (hf : SmoothScalar (𝓡∂ 3) f) {r : ℝ}
    (ht : H.face.initialTrace f r) :
    eLpNorm f 6 H.face.faceMeasure ≤ ENNReal.ofReal (traceConstant S₁ S₂ K) *
      (eLpNorm (H.face.sectionGradient f) 2 H.face.faceMeasure +
        eLpNorm (H.face.Lf f) 2 H.face.faceMeasure + eLpNorm f 2 H.face.faceMeasure +
          ENNReal.ofReal r) := by
  have hs : Icc H.birth.val b ⊆ J.carrier :=
    (Icc_subset_Icc_left (h.interval.le H.birth.property).1).trans h.interval.ge
  let T := h.nullSlab θ e hs v H.before
  have hT : range H.j = T.carrier := hr
  have hf' := Coarea.scalar_contMDiff hf
  have key := h.face_six θ e hs v H.before (S₁ := S₁) (S₂ := S₂)
    (H.face.ambient_regular T hT hf')
  have h₁ : NullFace.ambient H.j f ∘ H.j = f := funext fun q => H.face.ambient_apply f q
  have h₂ : T.sectionRate (NullFace.ambient H.j f) ∘ H.j = H.face.sectionGradient f :=
    funext fun q => H.face.ambient_section T hT hf' q
  have h₃ : T.nullRate (NullFace.ambient H.j f) ∘ H.j = H.face.Lf f :=
    funext fun q => H.face.ambient_null T hT hf' q
  have h₄ := (H.face.initialTrace_slab T hT f r).mp ht
  change eLpNorm _ 6 T.nullMeasure ≤ _ * (eLpNorm (T.sectionRate _) 2 T.nullMeasure +
    eLpNorm (T.nullRate _) 2 T.nullMeasure + eLpNorm _ 2 T.nullMeasure + T.initial.half _) at key
  rw [← H.face.norm_slab T hT,← H.face.norm_slab T hT,← H.face.norm_slab T hT,
    ← H.face.norm_slab T hT,h₁,h₂,h₃,h₄.2] at key
  exact key

omit [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] in
/-- The weak regularity test follows from (H1) with any larger constant. -/
theorem weak_condition {C : ℝ} (hC : 1 ≤ C) (hK : traceConstant S₁ S₂ K ≤ C)
    (hH : eLpNorm (H.face.derivativeLength H.face.L) 3 H.face.faceMeasure +
      eLpNorm (H.face.derivativeLength H.face.Nfield) 3 H.face.faceMeasure ≤ ENNReal.ofReal C) :
    H.face.WeakRegular C where
  one_le := hC
  H1 := hH
  H2 _ hf _ _ _ _ ht := (H.sobolev_condition h θ e hr S₁ S₂ hf ht).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hK) _)

end Curvature.Atoms.Face
