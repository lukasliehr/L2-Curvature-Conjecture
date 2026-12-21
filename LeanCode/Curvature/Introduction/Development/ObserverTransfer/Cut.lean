import Curvature.Introduction.Development.Observer.Basic
import Curvature.Introduction.Development.Shift.Geometry
import Curvature.Introduction.Development.Slabs.Ambient

/-!
# Observer integrals on restricted and translated time domains

In `st:fm208-2:observer-transfer` the jet on a cut includes all ambient
slots even at its new faces. Its observer length agrees pointwise with
the old one and the full leaf volumes correspond by the leaf isometry.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature
open Harmonic (X)
open Temporal (Leaf shiftedClock shiftedCharts shiftedManifold shiftedDiffeo)
open TimeCut (Cut restricted leafCharts leafManifold leafDiffeomorph)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {J : Time.Domain}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

namespace Temporal.Space

variable (h : Space I g J t)

theorem H_isometry {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
    [FiniteDimensional ℝ E'] {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ N]
    {f : BilinearField I' N} {u : N → ℝ} {K : Time.Domain}
    [∀ s : K, ChartedSpace X (Leaf K u s)] [∀ s : K, IsManifold S ∞ (Leaf K u s)]
    [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    (k : Space I' f K u) (s : J) (r : K) (e : Leaf J t s ≃ₘ^∞⟮S,S⟯ Leaf K u r)
    (he : inducedField S S e (inducedField S I' (inclusion K u r) f) =
      inducedField S I (inclusion J t s) g)
    (hj : ∀ j p, h.observerLength s (h.curvatureJet s j) p =
      k.observerLength r (k.curvatureJet r j) (e p)) (m : ℕ) :
    h.H s m = k.H r m := by
  letI : SecondCountableTopology (Leaf J t s) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  letI : SecondCountableTopology (Leaf K u r) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hm : (h.volume s).map e = k.volume r :=
    IsometricPullback.volume_pushforward e (h.slab.slice_metric s) (k.slab.slice_metric r)
      he (EuclideanSpace.basisFun (Fin 3) ℝ)
  have he' : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  apply Finset.sum_congr rfl
  intro j _
  have heq : h.observerLength s (h.curvatureJet s j) = k.observerLength r (k.curvatureJet r j) ∘ e :=
    funext (hj j)
  rw [observerSize,observerSize,observerLp,observerLp,heq,← hm,he'.eLpNorm_map_measure]

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
private theorem observer_congr (hg : IsLorentzian I g) {x : M}
    {v w : TangentSpace I x} (hv : g x v v = -1) (hw : g x w w = -1)
    (he : v = w) {j : ℕ} (A : Tensor (TangentSpace I x) 0 j) :
    hg.observerNorm hv A = hg.observerNorm hw A := by subst v; rfl

theorem H_shift {s : ℝ} (hs : IsLeast J.carrier s) (τ : J.rebase hs) (m : ℕ) :
    letI := shiftedCharts (t := t) hs
    letI := shiftedManifold (t := t) hs
    (h.shiftedSpace hs).H τ m = h.H (J.oldTime hs τ) m := by
  letI := shiftedCharts (t := t) hs
  letI := shiftedManifold (t := t) hs
  let k := h.shiftedSpace hs
  refine k.H_isometry h τ (J.oldTime hs τ) (shiftedDiffeo hs τ)
    (h.shifted_metric hs τ) (fun j p => ?_) m
  exact observer_congr h.slab.metric (k.slab.unit p.val) (h.slab.unit p.val)
    (congrFun (h.shifted_normal s) p.val) (h.slab.metric.jetTensor j p.val)

end Temporal.Space

namespace TimeCut.Structure
variable {K : Time.Domain} (C : Structure I t K) (h : Temporal.Space I g J t)
    (hK : K.carrier ⊆ J.carrier)

theorem H_eq (s : K) (m : ℕ) :
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) hK
    letI := leafManifold (t := t) hK
    (C.temporalSpace h hK).H s m = h.H (K.inclusion hK s) m := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) hK
  letI := leafManifold (t := t) hK
  exact (C.temporalSpace h hK).H_isometry h s (K.inclusion hK s)
    (leafDiffeomorph hK s) (C.leaf_isometry h hK s).symm
    (fun j p => C.curvature_length h hK p.val j) m

end TimeCut.Structure
end Curvature
