import Curvature.Geometry.IsometricPullbacks.Intrinsic

/-!
# Geometric pullback by a Riemannian isometry

`st:fm208-1:isometric-pullbacks` (part20.tex, lines 6022–6112).
The source and target share a finite-dimensional Euclidean model
but their carrier universes are independent. The open-domain and
whole-manifold formulations use the same mixed tensor pullback.
No connectedness, nonemptiness or finiteness of an integral is
required for the extended distance and size identities.
-/

open Filter Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.IsometricPullback

variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
    (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M N ∞) {r s : ℕ}
local notation "I" => 𝓘(ℝ,E)
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E) ∞ N]
    {g : BilinearField 𝓘(ℝ,E) M} {h : BilinearField 𝓘(ℝ,E) N}
    (hg : IsRiemannian 𝓘(ℝ,E) g) (hh : IsRiemannian 𝓘(ℝ,E) h)
    (he : inducedField 𝓘(ℝ,E) 𝓘(ℝ,E) e h = g)
open MeasureTheory

theorem pull_symm (A : Tensor.Field E M r s) : pull e (pull e.symm A) = A := by
  funext p
  let χ := chartAt E p
  have hχ : χ ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hp : p ∈ χ.source := mem_chart_source E p
  let b := finBasis ℝ E
  apply (Tensor.components (Atlas.coordinateBasis hχ hp b) r s).injective
  funext ij
  rw [← Tensor.inChart_apply b hχ hp,← Tensor.inChart_apply b hχ hp]
  have h := entries e b (chart_atlas e.symm hχ) (pull e.symm A) ij.1 ij.2
  rw [chart_roundtrip] at h
  exact (h (χ.map_source hp)).trans (entries e.symm b hχ A ij.1 ij.2 (χ.map_source hp))

theorem regular_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    {A : Tensor.Field E N r s} {U : Set N} {k : ℕ∞ω} :
    Tensor.RegularOn b k (pull e A) (e ⁻¹' U) ↔ Tensor.RegularOn b k A U := by
  refine ⟨fun hA => ?_,pull_regular e b⟩
  have h' := pull_regular e.symm b hA
  have heq : e.symm ⁻¹' (e ⁻¹' U) = U := by ext; simp
  have hrt : pull e.symm (pull e A) = A := pull_symm e.symm A
  rwa [heq,hrt] at h'

include he

theorem inverseTensorField : hg.inverseTensorField = pull e hh.inverseTensorField := by
  apply (hg.lowerSlot (0 : Fin 2) (0 : Fin 1)).injective
  apply (hg.lowerSlot (0 : Fin 1) (0 : Fin 2)).injective
  rw [Tensor.lower_inverseField,lowerSlot e hg hh he,lowerSlot e hg hh he,
    Tensor.lower_inverseField,form e he]

theorem connection {Z : ∀ p : M, TangentSpace I p} {p : M}
    (hZ : ContMDiffAt I (I).tangent ∞ (T% Z) p) (v : TangentSpace I p) :
    mfderiv I I e p (hg.vectorDerivative Z p v) =
      hh.vectorDerivative (VectorField.mpullback I I e.symm Z) (e p) (mfderiv I I e p v) :=
  MetricTransport.push_connection e hg.toSmoothMetric hh.toSmoothMetric rfl he
    BoundarylessManifold.isInteriorPoint hZ v

theorem dist [T2Space M] [T2Space N] [PreconnectedSpace M] [PreconnectedSpace N] (x y : M) :
    hg.dist x y = hh.dist (e x) (e y) :=
  congrArg ENNReal.toReal (edist e hg hh he x y)

variable [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

theorem tensor_eLpNorm_on {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {U : Set M} (hU : MeasurableSet U)
    {A : Tensor.Field E M r s} {B : Tensor.Field E N r s}
    (hA : ∀ x ∈ U, A x = pull e B x) (p : ℝ≥0∞) :
    eLpNorm (fun x => hg.tensorNorm (A x)) p ((hg.volumeMeasure b).restrict U) =
      eLpNorm (fun y => hh.tensorNorm (B y)) p ((hh.volumeMeasure b).restrict (e '' U)) := by
  rw [← tensor_eLpNorm e hg hh he b U B]
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hU] with x hx using congrArg hg.tensorNorm (hA x hx)

end Curvature.IsometricPullback
