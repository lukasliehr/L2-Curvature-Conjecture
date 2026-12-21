import Curvature.Cartan.Represented.Coarea.Face

/-!
# Disintegration of a signed phase cut

Definition 122.11 (st:cartan-wave:represented), step 1. The factor b
is the given phase coefficient, with T(u) negative on the interior.
Both the integral identity and Borel measurability of the inner
integral include the empty and singleton cuts.
-/

open Filter Module Set MeasureTheory IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Cartan
open Harmonic (X)
open Temporal (Leaf inclusion)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

namespace PhaseFamily
open Coarea

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} {h : ReferenceSlab C J a b Φ}
    {Γ : Type*} [MeasurableSpace Γ] [MeasurableSpace M] {ν : Measure Γ} {C₀ : ℝ}
    (P : PhaseFamily h C₀ ν) (γ : Γ) (w : Angular.Sphere)

variable [MeasurableSpace E] [BorelSpace E] [BorelSpace M]
    [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ E)

attribute [local instance] leafCountable

def faceIntegral (f : M → ℝ≥0∞) (v : ℝ) :=
  ∫⁻ q, f q.val * ENNReal.ofReal (P.B γ w q.val) ∂P.faceMeasure γ w v

omit [MeasurableSpace E] [BorelSpace E] in
theorem faceIntegral_eq (hi : (interior (P.cut γ)).Nonempty) (f : M → ℝ≥0∞) (v : ℝ) :
    P.faceIntegral γ w f v =
      ∫⁻ q, f q.val.val * ENNReal.ofReal ((P.faceSetting γ w hi).b q.val)
        ∂(P.faceSetting γ w hi).nuL v := by
  rw [faceIntegral,P.face_apply γ w hi]
  apply lintegral_congr
  intro q
  rw [P.face_b]
  rfl

theorem cut_coarea {f : M → ℝ≥0∞} (hf : Measurable f) :
    Measurable (P.faceIntegral γ w f) ∧
    (∫⁻ p in t ⁻¹' P.cut γ, f p ∂h.spacetime e) =
      ∫⁻ v : ℝ, P.faceIntegral γ w f v := by
  by_cases hi : (interior (P.cut γ)).Nonempty
  · let δ := (P.faceSetting γ w hi).volume_disintegration e
    have H := δ.disintegrate (f ∘ Subtype.val) (hf.comp measurable_subtype_coe)
    have hm := δ.sections (f ∘ Subtype.val) (hf.comp measurable_subtype_coe)
    have he := funext (P.faceIntegral_eq γ w hi f)
    rw [he]
    exact ⟨hm,(P.open_lintegral γ e hi hf).trans H⟩
  · have he : P.faceIntegral γ w f = 0 := by
      funext v
      rw [faceIntegral,P.face_empty _ _ hi,lintegral_zero_measure]
      rfl
    rw [he,P.restrict_lintegral γ e hf,not_nonempty_iff_eq_empty.mp hi,setLIntegral_empty]
    exact ⟨measurable_const,lintegral_zero.symm⟩

end PhaseFamily
end Curvature.Cartan
