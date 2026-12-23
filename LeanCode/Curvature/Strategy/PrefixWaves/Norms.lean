import Curvature.ProductSlab.Completion
import Curvature.Strategy.PrefixWaves.Coefficients
import Curvature.Strategy.PrefixWaves.Faces

/-!
# Sobolev and connection bounds for wave data

Lemma `st:fd152-2:wave-norms`. For prefix inputs with the normal comparison `Λ = 2e^{2d₀}`, angular
charts and lapse bounds with the constant C, item 2 of the fixed-face data holds with
`K_W = 32 + 3C₆ + 2√2 + C`, where `C₆ = √2·(4/√3)Λ^{3/2}`, and the coefficient sum of item 3 is at
most `K_W m`. The constant is chosen before the datum, the prefix and its sizes. The slice bound
covers tensors of every valence, and the real and complex gradient completions with their `L⁶`
representatives. The section bound holds on every section, for real and for complex functions.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.PrefixWaves

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open GlobalChart (sobolevFactor)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (prefixConstant)
open Optical.NormalizedPhase.Interval
open ProductSlab (valueSize gradientSize)
open Provisional
open Restart.Completed (length)
open Strichartz.FixedFace (TensorSobolev fullCoefficientSize)
open _root_.Curvature.Sobolev.Homogeneous (DotH1)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- Item 2 of `st:fm149-1:wave-data` with the constant K, and the coefficient sum of item 3 at the
bound `Km`. -/
structure WaveNorms {S : ℝ} (D : ProductSlab.Data S) (K m : ℝ) : Prop where
  one_le : 1 ≤ K
  /-- The slice inequality for compactly supported smooth tensors of every valence. -/
  tensors : TensorSobolev D.toFramed D.full K
  /-- The slice inequality on the real gradient completion, for the `L⁶` representative. -/
  completion : ∀ (r : D.full.J) (u : DotH1 ℝ ℝ), valueSize (D.form D.full r) u ≤
    ENNReal.ofReal K * gradientSize (D.form D.full r) u
  /-- The slice inequality on the complex gradient completion. -/
  complex_completion : ∀ (r : D.full.J) (u : DotH1 ℂ ℂ), valueSize (D.form D.full r) u ≤
    ENNReal.ofReal K * gradientSize (D.form D.full r) u
  /-- The section inequality on every slice and section. -/
  traces : ∀ (σ : Sign) (θ : Sphere) (c : ℝ) (t : D.full.J) (f : Space → ℝ), ContDiff ℝ ∞ f →
    eLpNorm f 6 (D.μ (D.time D.full t)) < ⊤ →
    eLpNorm (fun x => length (D.form D.full t x) (fderiv ℝ f x)) 2 (D.μ (D.time D.full t)) < ⊤ →
    eLpNorm f 4 (D.area D.full σ θ c t) ^ 4 ≤ ENNReal.ofReal K *
      eLpNorm f 6 (D.μ (D.time D.full t)) ^ 3 *
        eLpNorm (fun x => length (D.form D.full t x) (fderiv ℝ f x)) 2 (D.μ (D.time D.full t))
  /-- The section inequality for complex functions. -/
  complex_traces : ∀ (σ : Sign) (θ : Sphere) (c : ℝ) (t : D.full.J) (f : Space → ℂ),
    ContDiff ℝ ∞ f → eLpNorm f 6 (D.μ (D.time D.full t)) < ⊤ →
    eLpNorm (fun x => length (D.form D.full t x) (fderiv ℝ f x)) 2 (D.μ (D.time D.full t)) < ⊤ →
    eLpNorm f 4 (D.area D.full σ θ c t) ^ 4 ≤ ENNReal.ofReal K *
      eLpNorm f 6 (D.μ (D.time D.full t)) ^ 3 *
        eLpNorm (fun x => length (D.form D.full t x) (fderiv ℝ f x)) 2 (D.μ (D.time D.full t))
  /-- The displayed sum of the coefficient norms, for all lowered entries. -/
  coefficients : fullCoefficientSize D.toFramed D.full ≤ ENNReal.ofReal (K * m)

/-- The section inequality in the form used by the fixed-face data. -/
theorem WaveNorms.sections {S K m : ℝ} {D : ProductSlab.Data S} (h : WaveNorms D K m) :
    D.Sections D.full K := fun H r _ f hf h₆ h₂ => h.traces H.σ H.θ H.c r f hf h₆ h₂

/-- The constant `K_W = 32 + 3C₆ + 2√2 + C`. -/
def waveConstant (d₀ C : ℝ) : ℝ := 32 + 3 * sixConstant (prefixConstant d₀) + 2 * √2 + C

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d d₀ C K₀ Λ : ℝ}
    {z : Sizes}

/-- The lapse and the metric of a prefix satisfy the bounds of a cut on the full interval. -/
theorem prefix_cut (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ) {K : ℝ} (hK : 1 ≤ K) :
    I.labelled.Cut I.labelled.full Λ K where
  one_le_lam := hc.one_le
  one_le := hK
  lapse q := by
    rw [labelled_lapse]
    exact I.lapse_mem (incl_slab I.labelled.full q)
  metric := labelled_comparable hc

/-- **Lemma** `st:fd152-2:wave-norms`, with an explicit constant. -/
theorem wave_norms (I : Inputs P D hs S d z) (hc : Compared I.toFramed (prefixConstant d₀))
    (R : AngularRecord I K₀) (hL : I.LapseBounded C) :
    WaveNorms I.labelled (waveConstant d₀ C) z.m := by
  have h₂ : 0 ≤ √2 := Real.sqrt_nonneg _
  have h₆ : √2 ≤ sixConstant (prefixConstant d₀) := sqrt_two_le hc.one_le
  have hf : 1 ≤ sobolevFactor (prefixConstant d₀) := ReferenceLapse.one_le_sobolev hc.one_le
  have hs : sobolevFactor (prefixConstant d₀) ≤ sixConstant (prefixConstant d₀) :=
    le_mul_of_one_le_left (zero_le_one.trans hf) (Real.one_le_sqrt.mpr one_le_two)
  have hC : 1 ≤ C := hL.one
  have h32 : 32 ≤ waveConstant d₀ C := by
    unfold waveConstant
    linarith
  have hK : 1 ≤ waveConstant d₀ C := le_trans (by norm_num) h32
  have hT : TensorSobolev I.labelled.toFramed I.labelled.full (waveConstant d₀ C) :=
    tensorSobolev_mono (tensorSobolev hc) (by
      change sobolevFactor (prefixConstant d₀) ≤ _
      unfold waveConstant
      linarith)
  have hcut := prefix_cut I hc hK
  have hm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (σ : Sign) (θ : Sphere) (c : ℝ)
      (t : I.labelled.full.J) (f : Space → E) (hf : ContDiff ℝ ∞ f)
      (h₆ : eLpNorm f 6 (I.labelled.μ (I.labelled.time I.labelled.full t)) < ⊤)
      (h₂ : eLpNorm (fun x => length (I.labelled.form I.labelled.full t x) (fderiv ℝ f x)) 2
        (I.labelled.μ (I.labelled.time I.labelled.full t)) < ⊤) :
      eLpNorm f 4 (I.labelled.area I.labelled.full σ θ c t) ^ 4 ≤
        ENNReal.ofReal (waveConstant d₀ C) *
          eLpNorm f 6 (I.labelled.μ (I.labelled.time I.labelled.full t)) ^ 3 *
            eLpNorm (fun x => length (I.labelled.form I.labelled.full t x) (fderiv ℝ f x)) 2
              (I.labelled.μ (I.labelled.time I.labelled.full t)) :=
    (prefix_trace R σ θ c t hf h₆ h₂).trans (mul_le_mul_left (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal h32) _) _)
  refine ⟨hK,hT,ProductSlab.Framed.Sobolev.completion _ _ hcut hT.sobolev,
    ProductSlab.Framed.Sobolev.completion _ _ hcut hT.sobolev,hm,hm,
    (coefficient_bound hc hL).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  refine mul_le_mul_of_nonneg_right ?_ z.m_mem.1.le
  unfold waveConstant
  linarith

/-- **Lemma** `st:fd152-2:wave-norms`. The constant `K_W ≥ 1` depends only on the distortion
parameter and the lapse constant. -/
theorem exists_wave_norms (P : Choices p) (d₀ : ℝ) {C : ℝ} (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d K₀ : ℝ} {z : Sizes}
      (I : Inputs P D hs S d z), Compared I.toFramed (prefixConstant d₀) → AngularRecord I K₀ →
        I.LapseBounded C → WaveNorms I.labelled K z.m := by
  refine ⟨waveConstant d₀ C,?_,fun I hc R hL => wave_norms I hc R hL⟩
  have hs : 0 ≤ sixConstant (prefixConstant d₀) := mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg Sobolev.S₃_pos.le (Real.rpow_nonneg (by unfold prefixConstant; positivity) _))
  have h₂ : 0 ≤ √2 := Real.sqrt_nonneg _
  unfold waveConstant
  linarith

end Curvature.Strategy.PrefixWaves
