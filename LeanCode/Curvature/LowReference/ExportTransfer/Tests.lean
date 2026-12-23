import Curvature.Green.Energy.Chain
import Curvature.LowReference.ExportGeometry.Isometry
import Curvature.LowReference.ExportTransfer.Leaves

/-!
# The scalar Sobolev inequality on corresponding leaves

For `st:fd180-7:cartan`. Corresponding leaves of two clocks are isometric. The scalar inequality
`‖w‖₆ ≤ K‖dw‖₂` for real smooth compact tests therefore holds on a leaf of the second slab with the
constant of the corresponding leaf of the first one.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.LowReference.ExportTransfer

open Connection (Setting)
open Green (covectorLength)
open Harmonic (X volumeMeasure)
open Recovery

/-- The Sobolev inputs only depend on the metric. -/
theorem sobolevInput_congr {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [IsManifold 𝓘(ℝ,X) ∞ N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    {b b' : BilinearField 𝓘(ℝ,X) N} (hb : IsRiemannian 𝓘(ℝ,X) b) (hb' : IsRiemannian 𝓘(ℝ,X) b')
    (h : b = b') {K : ℝ} (H : SobolevInput hb K) : SobolevInput hb' K := by
  subst h
  exact H

variable {E₀ H₀ M₀ E H M : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [TopologicalSpace H₀] [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [IsManifold I₀ ∞ M₀] {g₀ : BilinearField I₀ M₀} {t₀ : M₀ → ℝ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {g : BilinearField I M} {t : M → ℝ} {C₀ : Setting I₀ g₀ t₀} {C : Setting I g t}
  {J₀ J : Time.Interval} {j₀ : J₀ → X → M₀} {P : J → Type*} [∀ s, TopologicalSpace (P s)]
  [∀ s, ChartedSpace X (P s)] [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)]
  [∀ s, SecondCountableTopology (P s)] [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)]
  {j : ∀ s, P s → M} {h₀ : FramedSlab C₀ J₀ (fun _ => X) j₀} {h : FramedSlab C J P j}
  {e : J ≃ᵐ J₀} {y : J → X → M}

/-- The scalar Sobolev inequality for compact tests on the leaf at the time `τ`. -/
theorem SameLeaves.sobolev (S : SameLeaves h₀ h e y) {K : ℝ} (τ : J)
    (H₁ : SobolevInput (C₀.spatial (h₀.level (e τ))) K) {w : P τ → ℝ}
    (hw : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ w) (hc : HasCompactSupport w) :
    eLpNorm w 6 (h.leaves.measure τ) ≤ ENNReal.ofReal K *
      eLpNorm (covectorLength (inducedField 𝓘(ℝ,X) I (j τ) g) (mvfderiv 𝓘(ℝ,X) w)) 2
        (h.leaves.measure τ) := by
  obtain ⟨a,-,ha,-⟩ := exists_label C (S.level τ) (h.level τ)
  have hb := C.spatial (S.level τ)
  have hb' := C.spatial (h.level τ)
  have H₂ : SobolevInput hb K := sobolevInput_congr _ hb (S.metric τ) H₁
  let v : Hilbert.ManifoldEnergy.tests X :=
    ⟨w ∘ a,hw.comp a.contMDiff,hc.comp_homeomorph a.toHomeomorph⟩
  letI : IsLocallyFiniteMeasure (volumeMeasure hb) :=
    (hb.volumeMeasure_properties (EuclideanSpace.basisFun (Fin 3) ℝ)).1
  have hv : MemLp v.val 2 (volumeMeasure hb) :=
    v.property.1.continuous.memLp_of_hasCompactSupport v.property.2
  have h₁ := H₂.embedding 2 6 (.inl ⟨rfl,rfl⟩) v.val v.property.1 (Green.Energy.test_mem v hb)
    ⟨2,by norm_num,by norm_num,hv⟩
  have hd (x : X) : covectorLength (inducedField 𝓘(ℝ,X) I (j τ) g) (mvfderiv 𝓘(ℝ,X) w) (a x) =
      covectorLength (inducedField 𝓘(ℝ,X) I (y τ) g) (mvfderiv 𝓘(ℝ,X) (w ∘ a)) x := by
    rw [LeafHessian.length_differential hb,LeafHessian.length_differential hb']
    exact ExportGeometry.differential_image a hb hb' ha hw x
  have h₂ := ExportGeometry.scalar_image a hb hb' ha w 6
  have h₃ := ExportGeometry.scalar_image a hb hb' ha
    (covectorLength (inducedField 𝓘(ℝ,X) I (j τ) g) (mvfderiv 𝓘(ℝ,X) w)) 2
  simp only [hd] at h₃
  exact (h₂.trans_le h₁).trans_eq (congrArg (ENNReal.ofReal K * ·) h₃.symm)

end Curvature.LowReference.ExportTransfer
