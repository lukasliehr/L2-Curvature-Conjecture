import Curvature.Graph.Heights.Translation.Inverse
import Curvature.Graph.WeakCoordinates.Pull

/-!
# Substitution under the local translation

The inverse Jacobian bound controls the pushforward of the original
open-ball measure. In particular the pullback is independent of every
choice of completed-measurable representative.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index label working)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} {S : Selection p E} {i : Index S}
    (P : Ball S i) {h x : X}

theorem pushforward (hh : P.small h) :
    P.μ.map (P.move h) ≤ (8:ℝ≥0∞) • P.μ := by
  refine Measure.le_iff.mpr fun U hU => ?_
  have he : P.move h ⁻¹' U ∩ (P.O : Set X) = P.undo hh '' (U ∩ (P.O : Set X)) := by
    ext x
    constructor
    · exact fun hx => ⟨P.move h x,⟨hx.1,P.mem_move hh hx.2⟩,P.undo_move hh x⟩
    · rintro ⟨y,⟨hy,h⟩,rfl⟩
      exact ⟨by rwa [mem_preimage,P.move_undo],P.mem_undo hh h⟩
  rw [Measure.map_apply (P.move_smooth h).continuous.measurable hU,
    Measure.restrict_apply' P.O.isOpen.measurableSet,he,Measure.smul_apply,
    Measure.restrict_apply hU,smul_eq_mul]
  have hi := HarmonicBackground.open_substitution (m := volume) P.O.isOpen
    (hU.inter P.O.isOpen.measurableSet) inter_subset_right
    ((P.smooth_undo hh).differentiable (by simp)).differentiableOn
    (Function.LeftInverse.injective (P.move_undo hh)).injOn (fun _ => 1)
  simp only [setLIntegral_const,one_mul,mul_one] at hi
  rw [hi,← setLIntegral_const]
  exact setLIntegral_mono' (hU.inter P.O.isOpen.measurableSet) fun x _ =>
    (ENNReal.ofReal_le_ofReal (P.undo_det hh x)).trans_eq (by norm_num)

theorem move_ae (hh : P.small h) {R : X → Prop} (he : ∀ᵐ x ∂P.μ, R x) :
    ∀ᵐ x ∂P.μ, R (P.move h x) := by
  have ha := Measure.absolutelyContinuous_of_le_smul (P.pushforward hh)
  have hh' : Measure.QuasiMeasurePreserving (P.move h) P.μ P.μ :=
    ⟨(P.move_smooth h).continuous.measurable,ha⟩
  exact hh'.tendsto_ae.eventually he

def pullCost : ℝ≥0∞ := (8:ℝ≥0∞) ^ (1 / (4:ℝ≥0∞)).toReal

theorem pullCost_finite : pullCost ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (by norm_num)

variable {V : Type*} [NormedAddCommGroup V] {f : X → V}

theorem move_pull (hh : P.small h) (hf : MemLp f 4 P.μ) :
    MemLp (f ∘ P.move h) 4 P.μ ∧
      eLpNorm (f ∘ P.move h) 4 P.μ ≤ pullCost * eLpNorm f 4 P.μ := by
  have hm := (P.move_smooth h).continuous.measurable.aemeasurable (μ := P.μ)
  have he := (hf.smul_measure (by norm_num : (8:ℝ≥0∞) ≠ ⊤)).mono_measure (P.pushforward hh)
  refine ⟨he.comp_of_map hm,?_⟩
  rw [← eLpNorm_map_measure he.1 hm]
  exact (eLpNorm_mono_measure f (P.pushforward hh)).trans (eLpNorm_smul_measure_le _ _ _ _)

end Curvature.Graph.Heights.Ball
