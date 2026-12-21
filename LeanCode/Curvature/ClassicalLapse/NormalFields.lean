import Curvature.ClassicalLapse.NormalFields.Regular
import Curvature.ClassicalLapse.NormalFields.Second
import Curvature.ClassicalLapse.NormalData

/-!
# Evolution in the initial labels of a smooth development

Lemma `st:fd207-2:normal-fields` holds on every forward interval.
In particular the derivatives at zero are taken from the right.
The metric, second form, lapse and initial volume are those in
the original labels.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf ambient)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

universe u
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

open ClassicalLapse (TimeRegular SpatialRegular time_of_joint hessian square)
open Harmonic (metricMatrix volumeMeasure)

private theorem labelVolume_congr {f f' : BilinearField S D.M}
    (h : f = f') (hf : IsRiemannian S f) (hf' : IsRiemannian S f') :
    volumeMeasure hf = volumeMeasure hf' := by
  subst f'
  rfl

theorem labelVolume (s : J) :
    volumeMeasure (d.product.riemannian d.space s) = volumeMeasure D.metric :=
  (d.volume_eq s ⟨0,J.zero⟩).trans (labelVolume_congr (D := D) d.initial_metric _ _)

theorem labelRegular (hd : d.Smooth) {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ J.carrier)
    (χ : OpenPartialHomeomorph D.M X) (hχ : χ ∈ maximalAtlas S ∞ D.M) (i j : Fin 3) :
    TimeRegular (Icc a b) χ.target (fun r y => metricMatrix χ (d.product.metric r) y i j) ∧
    TimeRegular (Icc a b) χ.target (fun r y => metricMatrix χ (d.product.second d.space r) y i j) ∧
    SpatialRegular (Icc a b) χ.target (fun r => d.labelLapse r ∘ χ.symm) := by
  obtain ⟨hg,hk,hn⟩ := d.labelJoint hd χ hχ i j
  have hs : Icc a b ×ˢ χ.target ⊆ J.carrier ×ˢ χ.target := Set.prod_mono hJ Subset.rfl
  exact ⟨time_of_joint (uniqueDiffOn_Icc hab) χ.open_target (hg.mono hs),
    time_of_joint (uniqueDiffOn_Icc hab) χ.open_target (hk.mono hs),
    (time_of_joint (f := fun r => d.labelLapse r ∘ χ.symm)
      (uniqueDiffOn_Icc hab) χ.open_target (hn.mono hs)).1⟩

theorem normal_fields [NoncompactSpace D.M] (hd : d.Smooth) :
    d.product.metric 0 = D.g ∧ d.product.second d.space 0 = D.k ∧
    ∀ s : J, let H := d.product.riemannian d.space s
             let k := d.product.second d.space s.val
             let n := d.labelLapse s.val
             H.LengthComplete ∧ (∀ x u v, k x u v = k x v u) ∧
             Initial.Constraints H k ∧ volumeMeasure H = volumeMeasure D.metric ∧
             (∀ x, n x ∈ Ioc 0 1) ∧ (∀ ε : ℝ, 0 < ε → ∃ K : Set D.M,
               IsCompact K ∧ ∀ x ∉ K, |1-n x| < ε) ∧
             (∀ x, Harmonic.laplacian H n x = n x * Initial.normSq H k x) ∧
             ∀ (x : D.M) (u v : TangentSpace S x),
               HasDerivWithinAt (fun r => d.product.metric r x u v)
                 (-2 * n x * k x u v) J.carrier s.val ∧
               HasDerivWithinAt (fun r => d.product.second d.space r x u v)
                 (-hessian H n x u v + n x *
                   (H.ricciValue x u v - 2 * square (d.product.metric s.val) k x u v))
                 J.carrier s.val :=
  ⟨d.initial_metric,d.initial_second,fun s => ⟨d.label_complete s,(d.labelledDatum s).symmetric,
    d.labelConstraints s,d.labelVolume s,d.labelRange hd s,d.labelNormalized s,d.maximal_lapse s,
    fun x u v => ⟨d.labelEvol hd s x u v,d.labelSecond s x u v⟩⟩⟩

end Curvature.Development
