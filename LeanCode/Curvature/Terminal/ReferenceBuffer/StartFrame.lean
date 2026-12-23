import Curvature.Terminal.ReferenceBuffer.InitialEstimate

/-!
# The initial frame of a coefficient record

Step 1 of the proof of Theorem `st:a20-reference-buffer:main`, the constants `δ_i` and
`C_F^0 = C_f^0 C_i^chart`. If the weighted size d of a pair on `ℝ³` with a coefficient record is at
most `δ_i`, the pair satisfies the hypotheses of Corollary `st:coulomb:initial`, and the rotational
one-form of the frame `f₀` has the external `H¹` norm at most `C_F^0 d`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceBuffer

open Coulomb (formField)
open Coulomb.InitialFrame (SmallDatum chartSize initialFrame)
open Harmonic (X)
open Strategy.NormalGraph (SpaceData)
open Temporal (Leaf)

universe u

/-- The constants `δ_i` and `C_F^0` are absolute. -/
theorem start_frame : ∃ δ_i C_F : ℝ, 0 < δ_i ∧ 1 ≤ C_F ∧
    ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
      [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
      [BorelSpace M] {J : Time.Forward} {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ}
      [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
      [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
      {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} {H : SpaceData g₀ k₀} {ι : X → M} {F : ℝ × X → M}
      {d : Development H.datum (𝓡∂ 4) J g t ι F} {Λ₀ a : ℝ} {hb : CartesianBounds g₀ k₀ Λ₀}
      {c : WindowConstants} (_ : CoefficientWindow (H.initialCoordinates hb) d 0 a c),
      pairSize g₀ k₀ ≤ ENNReal.ofReal δ_i →
      ∃ hs : SmallDatum g₀ (formField k₀),
        let Γ := Coulomb.rotational hs.riemannian.toSmoothMetric (initialFrame g₀)
        ENNReal.ofReal (Coulomb.normH1 hs.riemannian Γ
          (Coulomb.cov hs.riemannian.toSmoothMetric Γ)) ≤
            ENNReal.ofReal C_F * pairSize g₀ k₀ := by
  obtain ⟨C_i,δ_i,hC,hδ,hi⟩ := Coulomb.InitialFrame.initial_chart
  obtain ⟨-,C_f,hC',hf⟩ := Coulomb.InitialFrame.initial_frame
  refine ⟨δ_i,C_f * C_i,hδ,one_le_mul_of_one_le_of_one_le hC' hC,?_⟩
  intro M _ _ _ _ _ _ _ J g t _ _ g₀ k₀ H ι F d Λ₀ a hb c W hd
  have e₁ : (H.initialCoordinates hb).g = g₀ := induced_refl g₀
  have e₂ : (H.initialCoordinates hb).k = k₀ := induced_refl k₀
  have hsize : chartSize (recordChart W) = pairSize g₀ k₀ := by
    rw [record_size W,e₁,e₂]
    rfl
  obtain ⟨h₁,-,h₂⟩ := hi (recordChart W) (hsize.trans_le hd)
  have hs := record_small W h₁
  rw [e₁,e₂] at hs
  obtain ⟨i₁,i₂⟩ := record_initial W
  rw [e₁] at i₁
  rw [e₂] at i₂
  refine ⟨hs,?_⟩
  obtain ⟨-,⟨h₃,-⟩,-,⟨-,h₄⟩,-⟩ := hf g₀ (formField k₀) hs
  have h₅ := le_add_self.trans (h₂ (fun x i => initialFrame g₀ i x) fun x i j => by
    rw [show (recordChart W).space.h (0,x) = g₀ x from congrFun i₁ x]
    exact h₃.orthonormal x i j)
  rw [hsize,i₁,i₂] at h₅
  refine ((le_self_add.trans (le_self_add.trans le_self_add)).trans h₄).trans ?_
  refine (mul_le_mul_right h₅ _).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (zero_le_one.trans hC')]

end Curvature.Terminal.ReferenceBuffer
