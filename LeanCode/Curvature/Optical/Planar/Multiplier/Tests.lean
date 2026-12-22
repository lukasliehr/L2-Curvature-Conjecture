import Curvature.Sharp.Fractional
import Curvature.Sharp.FrameComparison.Density
import Curvature.Initial.PlanarMultipliers.Extension
import Curvature.Initial.PlanarMultipliers.Dual
import Curvature.Initial.PlanarMultipliers.Distribution
import Curvature.Initial.EntireGraph.Basic

/-!
# Multiplication on scalar planar Sobolev spaces

For `st:fm096-2:leaf-multiplier` a bounded smooth real coefficient
with square integrable derivative acts on the two opposite orders.
Use the bilinear transpose at negative order. Its action on compact
tests is ordinary multiplication, even when the input is a distribution.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions SchwartzMap
noncomputable section

namespace Curvature.Optical.Planar.Multiplier

open Sharp (X Cutoff)
open Sharp.Fractional (cost cost_pos)
open Sharp.Frame (gradient complexGradient complexGradient_norm complexGradient_continuous
  complexGradient_weak)
open Sobolev (Hs)
open Sobolev.VectorDistribution (Test schwartz)
open Initial.PlanarMultipliers (Action core_rep extend physical represents)
open Initial.ForcedStrip.Norms (testProduct)
open Initial.ForcedStrip.Measurable (testMap)

variable {m : X → ℝ} {M D r a : ℝ}

def coeff (m : X → ℝ) (x : X) : ℂ := m x

theorem smooth (hm : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ (coeff m) :=
  Complex.ofRealCLM.contDiff.comp hm

theorem sup_bound (hb : ∀ x, |m x| ≤ M) :
    eLpNorm (coeff m) ⊤ volume ≤ ENNReal.ofReal M :=
  eLpNormEssSup_le_of_ae_bound (.of_forall fun x =>
    (Complex.norm_real (m x)).trans_le (by rw [Real.norm_eq_abs]; exact hb x))

theorem bounded (hm : ContDiff ℝ ∞ m) (hb : ∀ x, |m x| ≤ M) : MemLp (coeff m) ⊤ volume :=
  ⟨(smooth hm).continuous.aestronglyMeasurable,(sup_bound hb).trans_lt ENNReal.ofReal_lt_top⟩

theorem gradient_size (m : X → ℝ) (p : ℝ≥0∞) :
    eLpNorm (complexGradient m) p volume = eLpNorm (fderiv ℝ m) p volume :=
  eLpNorm_congr_norm_ae (.of_forall fun x =>
    (complexGradient_norm m x).trans (Initial.EntireGraph.norm_gradient m x))

theorem positive (C : Cutoff) (hr : r ∈ Ioo (0:ℝ) 1) (hm : ContDiff ℝ ∞ m)
    (hb : ∀ x, |m x| ≤ M) (hD : 0 ≤ D)
    (hg : eLpNorm (fderiv ℝ m) 2 volume ≤ ENNReal.ofReal D) :
    Nonempty (Action (coeff m) r (cost r * (M+D))) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  have hc := (gradient_size m 2).trans_le hg
  have hu : MemLp (complexGradient m) 2 volume :=
    ⟨(complexGradient_continuous hm).aestronglyMeasurable,hc.trans_lt ENNReal.ofReal_lt_top⟩
  have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top (sup_bound hb)
  have h₂ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
  rw [ENNReal.toReal_ofReal hM] at h₁
  rw [ENNReal.toReal_ofReal hD] at h₂
  refine extend (bounded hm hb) hr.1.le (mul_nonneg (cost_pos hr).le (add_nonneg hM hD)) ?_
  intro φ
  obtain ⟨v,hv,hn⟩ := Sharp.multiplier_Hs C hr (bounded hm hb) hu
    (complexGradient_weak hm) (testMap r φ)
  refine ⟨v,represents hr.1.le ?_,hn.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (cost_pos hr).le) (norm_nonneg _))⟩
  exact hv.trans ((physical hr.1.le (core_rep r φ)).mono fun x h =>
    congrArg (coeff m x * ·) h)

theorem both (C : Cutoff) (hr : r ∈ Ioo (0:ℝ) 1) (hm : ContDiff ℝ ∞ m)
    (hb : ∀ x, |m x| ≤ M) (hD : 0 ≤ D)
    (hg : eLpNorm (fderiv ℝ m) 2 volume ≤ ENNReal.ofReal D) (ha : a = r ∨ a = -r) :
    Nonempty (Action (coeff m) a (cost r * (M+D))) := by
  rcases ha with rfl | rfl
  · exact positive C hr hm hb hD hg
  obtain ⟨A⟩ := positive C hr hm hb hD hg
  exact A.negative (bounded hm hb) hr.1.le

theorem test_bound {L : ℝ} (hm : ContDiff ℝ ∞ m) (A : Action (coeff m) a L) (φ : Test 2 ℂ) :
    ‖Hs.ofSchwartz a (schwartz (testProduct (coeff m) (smooth hm) φ))‖ ≤
      L * ‖Hs.ofSchwartz a (schwartz φ)‖ := by
  have he := (A.test φ).unique (core_rep a (testProduct (coeff m) (smooth hm) φ))
  exact he ▸ A.estimate (testMap a φ)

theorem half_test (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, a = 1/2 ∨ a = -(1/2) →
      ∀ {m : X → ℝ}, ContDiff ℝ ∞ m → (∀ x, |m x| ≤ K) →
      eLpNorm (fderiv ℝ m) 2 volume ≤ ENNReal.ofReal K → ∀ φ : Test 2 ℂ,
      ∃ ψ : Test 2 ℂ, (∀ x, ψ x = (m x : ℂ) * φ x) ∧
        ‖Hs.ofSchwartz a (schwartz ψ)‖ ≤ C * ‖Hs.ofSchwartz a (schwartz φ)‖ := by
  have hr : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hc := cost_pos hr
  refine ⟨cost (1/2) * (K+K) + 1,by positivity,?_⟩
  intro a ha m hm hb hg φ
  obtain ⟨A⟩ := both Heat.Bands.Cutoff.standard hr hm hb hK hg ha
  exact ⟨testProduct _ (smooth hm) φ,fun _ => rfl,(test_bound hm A φ).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))⟩

end Curvature.Optical.Planar.Multiplier
