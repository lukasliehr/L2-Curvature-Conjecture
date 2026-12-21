import Curvature.Introduction.Development.AtlasCut.Transfer
import Curvature.Introduction.Development.Restriction
import Curvature.Geometry.IsometricPullbacks.Metric

/-!
# Admissibility on the initial-labelled restriction

Lemma 137.9 (`st:main:restriction`). The leaf map is the actual
diffeomorphism forgetting cut membership. Equality of the second forms
in the original labels determines the pullback on the full leaf. The
clock is allowed to be only C¹ for this assertion.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature
open Harmonic (X)
open Temporal (Leaf Parametrization)
open TimeCut (Cut restricted leafCharts leafManifold leafDiffeomorph)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

namespace IsometricPullback

variable {M N L : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L]
    [ChartedSpace X M] [ChartedSpace X N] [ChartedSpace X L]

theorem induced_comp {f : M → N} {g : N → L}
    (hf : ContMDiff S S ∞ f) (hg : ContMDiff S S ∞ g) (B : BilinearField S L) :
    inducedField S S f (inducedField S S g B) = inducedField S S (g ∘ f) B := by
  funext p
  ext u v
  rw [inducedField_apply,inducedField_apply,inducedField_apply,
    mfderiv_comp _ (hg.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)]
  rfl

theorem induced_injective (e : M ≃ₘ^∞⟮S,S⟯ N) :
    Function.Injective (inducedField S S e) := by
  intro B D he
  exact (IsometricPullback.symm e (show inducedField S S e B = inducedField S S e B from rfl)).symm.trans
    ((congrArg (inducedField S S e.symm) he).trans (IsometricPullback.symm e rfl))

end IsometricPullback

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ}

namespace TimeCut.Structure
variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold S ∞ N]
    {J K : Time.Domain} {F : ℝ × N → M}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (C : Structure I t K) (h : Temporal.Space I g J t) (P : Parametrization I g J t F)
    (hK : K.carrier ⊆ J.carrier)

include P in
theorem leaf_second (s : K) :
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) hK
    letI := leafManifold (t := t) hK
    inducedField S S (leafDiffeomorph hK s) (h.spacelike (K.inclusion hK s)).k =
      ((C.temporalSpace h hK).spacelike s).k := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) hK
  letI := leafManifold (t := t) hK
  let D := C.temporalSpace h hK
  let Q := C.parametrization h P hK
  let e := leafDiffeomorph (t := t) hK s
  have he : e ∘ Q.map s = P.map (K.inclusion hK s) :=
    funext fun x => Subtype.ext (P.restrict_val hK s.property x)
  apply IsometricPullback.induced_injective (Q.diffeo D s)
  change inducedField S S (Q.map s) (inducedField S S e _) =
    inducedField S S (Q.map s) (D.spacelike s).k
  rw [IsometricPullback.induced_comp (Q.map_smooth D s) e.contMDiff,he,
    ← P.second_pullback h,← Q.second_pullback D]
  exact (C.label_second h P hK s).symm

/-- The ambient cut and both full-leaf tensors supply the data for
transporting every weighted continuous exterior atlas. -/
def cutMap :
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) hK
    letI := leafManifold (t := t) hK
    h.CutMap (C.temporalSpace h hK) := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) hK
  letI := leafManifold (t := t) hK
  exact ⟨0,K.inclusion hK,fun _ => (zero_add _).symm,Subtype.val,
    Topology.IsEmbedding.subtypeVal,leafDiffeomorph hK,fun _ _ => rfl,
    fun s => (C.leaf_isometry h hK s).symm,C.leaf_second h P hK⟩

end TimeCut.Structure

namespace Development
variable [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J K : Time.Forward} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    {d : Development D I J g t ι F}

theorem Admissible.restrict (hd : d.Admissible) (hK : K.carrier ⊆ J.carrier) :
    let C := TimeCut.restrict d.space (K := K.toDomain) hK
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
    letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
    (d.restrict (K := K) hK).Admissible := by
  let C := TimeCut.restrict d.space (K := K.toDomain) hK
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
  exact (C.cutMap d.space d.product hK).admissible hd

end Development
end Curvature
