import Curvature.Initial.LeafAmplitude.Angular

/-!
# An own-leaf bound for an amplitude term

Lemma `st:fd085-1:leaf-amplitude`. The bound uses the pointwise
density supremum of the signed phase and the supremum of the
actual induced-area norms. A measurable angular set can have zero
area. No lower bound on the frequency is used.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Bounded)
open Inversion (Seed Sign p)
open Parabolic.Graph (Field)
open RadialPlancherel (profile)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (σ : Sign)
    {d : Space × Sphere → ℂ} {E : Set Sphere} {h : D} {R : ℝ}

namespace Phase
open ScalarSigns (timesRadius)
open Differentiate (normalization)

theorem leaf_amplitude_weighted (hd : Bounded d) (hE : MeasurableSet E)
    (hs : AngleSupport h E) (hρ : a.densitySup σ < ⊤) (hG : a.leafSup σ d E < ⊤) :
    MemLp (a.T σ hd h) 2 volume ∧
    lpNorm (a.T σ hd h) 2 volume ^ 2 ≤ 2*π * Angular.σ.real E * normalization^2 *
      (a.densitySup σ).toReal * (a.leafSup σ d E).toReal^2 * ‖(timesRadius h).val‖^2 := by
  have he := a.leaf_amplitude_extended σ hd hE hs
  have ht : ENNReal.ofReal (2*π) * Angular.σ E * ENNReal.ofReal (normalization^2) *
      a.densitySup σ * (a.leafSup σ d E)^2 * ‖(timesRadius h).val‖ₑ^2 < ⊤ := by finiteness
  have hm := (a.T_borel σ hd h).aestronglyMeasurable (μ := volume)
  refine ⟨⟨hm,(ENNReal.pow_lt_top_iff.mp (he.trans_lt ht)).resolve_right (by decide)⟩,?_⟩
  have hb := ENNReal.toReal_mono ht.ne he
  simp only [extended,ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (by positivity : 0 ≤ 2*π),ENNReal.toReal_ofReal (sq_nonneg _),toReal_eLpNorm hm,toReal_enorm]
    at hb
  exact hb

theorem leaf_amplitude (hd : Bounded d) (hE : MeasurableSet E)
    (hs : AngleSupport h E) (hb : BallSupport h R)
    (hρ : a.densitySup σ < ⊤) (hG : a.leafSup σ d E < ⊤) :
    MemLp (a.T σ hd h) 2 volume ∧
    lpNorm (a.T σ hd h) 2 volume ^ 2 ≤ 2*π * Angular.σ.real E * normalization^2 *
      (a.densitySup σ).toReal * (a.leafSup σ d E).toReal^2 * ‖(timesRadius h).val‖^2 ∧
    2*π * Angular.σ.real E * normalization^2 * (a.densitySup σ).toReal *
      (a.leafSup σ d E).toReal^2 * ‖(timesRadius h).val‖^2 ≤
      2*π * Angular.σ.real E * normalization^2 * (a.densitySup σ).toReal *
        (a.leafSup σ d E).toReal^2 * R^2 * ‖h.val‖^2 := by
  obtain ⟨hm,he⟩ := a.leaf_amplitude_weighted σ hd hE hs hρ hG
  refine ⟨hm,he,?_⟩
  rw [mul_assoc _ (R^2),← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (LeafAmplitude.weighted_bound hb) 2) (by positivity)

theorem leaf_amplitude_full (hd : Bounded d) (hρ : a.densitySup σ < ⊤)
    (hG : a.leafSup σ d univ < ⊤) (h : D) :
    MemLp (a.T σ hd h) 2 volume ∧
    lpNorm (a.T σ hd h) 2 volume ^ 2 ≤ 8*π^2 * normalization^2 *
      (a.densitySup σ).toReal * (a.leafSup σ d univ).toReal^2 * ‖(timesRadius h).val‖^2 := by
  have hs : AngleSupport h univ := .of_forall fun _ h' => (h' trivial).elim
  rw [show 8*π^2 = 2*π * Angular.σ.real univ by rw [Angular.sphere_mass]; ring]
  exact a.leaf_amplitude_weighted σ hd MeasurableSet.univ hs hρ hG

theorem leaf_amplitude_bound (hd : Bounded d) {A G : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G)
    (ha : a.densitySup σ ≤ ENNReal.ofReal A) (hg : a.leafSup σ d univ ≤ ENNReal.ofReal G)
    (h : D) :
    MemLp (a.T σ hd h) 2 volume ∧ lpNorm (a.T σ hd h) 2 volume ≤
      √(8*π^2 * normalization^2 * A) * G * ‖(timesRadius h).val‖ := by
  obtain ⟨hm,he⟩ := a.leaf_amplitude_full σ hd (ha.trans_lt ENNReal.ofReal_lt_top)
    (hg.trans_lt ENNReal.ofReal_lt_top) h
  refine ⟨hm,le_of_sq_le_sq (he.trans ?_) (by positivity)⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
  have h₂ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
  rw [ENNReal.toReal_ofReal hA] at h₁
  rw [ENNReal.toReal_ofReal hG] at h₂
  gcongr

end Phase
end Curvature.Initial.ScalarAssembly
