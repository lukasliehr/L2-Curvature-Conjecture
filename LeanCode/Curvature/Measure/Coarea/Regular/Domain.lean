import Curvature.Measure.Coarea.Regular.Global

/-!
# Borel functions on the open domain

Theorem 30.14 (`sc:coarea:regular-level`), parts (i) and (ii).
Take a function defined on the open set itself. The zero extension
is used only to apply the ambient disintegration theorem. The
absolute integral determines the Borel exceptional set.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Coarea

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

namespace RegularLevel

variable {g : BilinearField 𝓘(ℝ,E) M} {U : Set M} {u : M → ℝ}
    (h : RegularLevel g U u)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a : OrthonormalBasis ι ℝ E)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

variable [MeasurableSpace E] [BorelSpace E]

def restrictPoint {s : ℝ} (p : level U u s) : U := ⟨p.val,p.property.1⟩

theorem coarea_domain {f : U → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun s : ℝ => ∫⁻ p : level U u s, f (restrictPoint p) *
      ENNReal.ofReal (h.lapse p.val) ∂h.area s) ∧
    (∫⁻ p : U, f p ∂(h.metric.volumeMeasure a).comap Subtype.val) =
      ∫⁻ s : ℝ, ∫⁻ p : level U u s, f (restrictPoint p) *
        ENNReal.ofReal (h.lapse p.val) ∂h.area s := by
  let F : M → ℝ≥0∞ := Function.extend Subtype.val f (fun _ => 0)
  have he (p : U) : F p.val = f p := Subtype.val_injective.extend_apply _ _ _
  have hs (s : ℝ) (p : level U u s) : F p.val = f (restrictPoint p) := he (restrictPoint p)
  have hm : Measurable F :=
    (MeasurableEmbedding.subtype_coe h.open_set.measurableSet).measurable_extend hf measurable_const
  have hh := h.coarea a hm
  rw [← lintegral_subtype_comap h.open_set.measurableSet] at hh
  simpa only [hs,he] using hh

theorem coarea_domain_complex {f : U → ℂ} (hf : Measurable f)
    (hi : (∫⁻ p : U, ‖f p‖ₑ ∂(h.metric.volumeMeasure a).comap Subtype.val) < ⊤) :
    let G := fun s : ℝ => ∫ p : level U u s, h.lapse p.val • f (restrictPoint p) ∂h.area s
    let B := fun s : ℝ => ∫⁻ p : level U u s, ‖f (restrictPoint p)‖ₑ *
      ENNReal.ofReal (h.lapse p.val) ∂h.area s
    MeasurableSet {s | B s < ⊤} ∧ (∀ᵐ s ∂volume, B s < ⊤) ∧
    Measurable G ∧ Integrable G volume ∧
    (∫ p : U, f p ∂(h.metric.volumeMeasure a).comap Subtype.val) = ∫ s, G s := by
  let F : M → ℂ := Function.extend Subtype.val f (fun _ => 0)
  have he (p : U) : F p.val = f p := Subtype.val_injective.extend_apply _ _ _
  have hs (s : ℝ) (p : level U u s) : F p.val = f (restrictPoint p) := he (restrictPoint p)
  have hm : Measurable F :=
    (MeasurableEmbedding.subtype_coe h.open_set.measurableSet).measurable_extend hf measurable_const
  have ht : IntegrableOn F U (h.metric.volumeMeasure a) := by
    rw [integrableOn_iff_comap_subtypeVal h.open_set.measurableSet,
      show (F ∘ Subtype.val : U → ℂ) = f from funext he]
    exact ⟨hf.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr hi⟩
  have hh := h.coarea_complex a hm ht
  dsimp only at hh ⊢
  rw [← integral_subtype_comap h.open_set.measurableSet] at hh
  simpa only [hs,he] using hh

end RegularLevel
end Curvature.Coarea
