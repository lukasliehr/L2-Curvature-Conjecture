import Curvature.Strategy.Provisional.Bootstrap.Constants
import Curvature.Strategy.Provisional.Bootstrap.Suprema

/-!
# The improvement on one prefix

For `st:fd152-4:bootstrap`. On a prefix whose labels have the cap, lapse and ordinary bounds of the
constants and whose first row is at most `h`, the sharp theorem improves the first row to `C_sη`.
The parallel frame then has the deviations `K_f(1+C_br)η`. The increments along the rays and the
cap values bound the second row by `(C_o+2C+3C_s)η`, and the third row is a part of the second.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (prefixConstant)
open Optical
open Optical.Bootstrap.SharpEstimate (Conclusion Full)
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (tau)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {S d d₀ : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}
    {I : Inputs P D hs S d z}

/-- The arithmetic of the second row: `C_oη + (Cε+B²) + (Cε+2B) ≤ (C_o+2C+3C_s)η` for `B = C_sη ≤ 1`
and `ε ≤ η`. -/
theorem second_row_cost {Co C Cs Cbr ε η : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C) (hs : 0 ≤ Cs)
    (hε : ε ≤ η) (h₁ : Cs*η ≤ 1) (hc : Co + 2*C + 3*Cs ≤ Cbr) :
    Co*η + (C*ε + (Cs*η)^2) + (C*ε + 2*(Cs*η)) ≤ Cbr*η := by
  have h₂ : C*ε ≤ C*η := mul_le_mul_of_nonneg_left hε hC
  have h₃ : (Cs*η)^2 ≤ Cs*η := by
    rw [sq]
    exact mul_le_of_le_one_left (mul_nonneg hs hη) h₁
  have h₄ := mul_le_mul_of_nonneg_right hc hη
  linarith

/-- The improvement step for labels with the bounds of the constants. -/
theorem prefix_improvement {k : BootstrapConstants d₀} {N : NormalRecord I d₀}
    {R : I.Qualitative N.comparison} {h h₁ η₁ B : ℝ} (hh : 0 < h) (hsize : h ≤ k.size)
    (hbr : 4 * k.broad * z.η ≤ h) (hsum : k.ordinary + 2*k.initial + 3*k.sharp ≤ k.broad)
    (hcap : CapBounds R.toLabelCharts P.seed.heat D.d.η.toReal k.initial)
    (H : R.toPrefixLabels.Comparison k.chart) (hlap : I.LapseBounded k.lapse)
    (hord : I.Ordinary (hc := N.comparison) R.toPrefixLabels k.ordinary)
    (hb : ∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 S, ∀ x : Space, I.transported.b σ (t,x) θ ≤ 2)
    (hframe : ∀ (J : R.toPrefixLabels.FrameInputs P.seed.heat k.chart k.initial k.ordinary k.lapse
      D.d.η.toReal z.η (k.broad * z.η)) (σ : Sign) (θ : Sphere) (v : ℝ),
        (R.graphChart σ θ).ParallelFrame I.orientation v (J.broad σ θ v) k.frame)
    (hsharp : Conclusion P.seed.fourier P.seed.heat
      (sharpCost (prefixConstant d₀) k.chart k.frame k.initial k.ordinary k.lapse) h₁ η₁ B)
    (hh₁ : h ≤ h₁) (hη₁ : z.η ≤ η₁) (hB : B ≤ k.sharp)
    (hrow : I.runningRow 0 S ≤ ENNReal.ofReal h) :
    (∀ i, I.runningRow i S ≤ ENNReal.ofReal (k.broad * z.η)) ∧ PrefixBootstrap k h I N R := by
  have hη : 0 < z.η := z.η_mem.1
  have hs₁ := k.one_sharp
  have hb₁ := k.one_broad
  have hh2 : h ≤ 1 := hsize.trans (k.size_mem.2.trans (by norm_num))
  have hsb : k.sharp * z.η ≤ k.broad * z.η := mul_le_mul_of_nonneg_right k.sharp_le hη.le
  have hbη : k.broad * z.η ≤ 1 := by nlinarith
  have hbη₀ : 0 ≤ k.broad * z.η := by positivity
  have J : R.toPrefixLabels.SharpInputs P.seed.heat k.chart k.initial k.ordinary k.lapse
      D.d.η.toReal z.m z.η h :=
    I.sharpInputs H hcap hord hlap ⟨hh.le,hh2⟩
      (fun σ θ v => (rayRow_le_runningRow _ σ θ v S).trans hrow) R.paths
  obtain ⟨hl,hf⟩ := J.all_full k.one_frame P.seed.fourier hη hsharp hh₁ hη₁
  have hf' (σ : Sign) (θ : Sphere) (v : ℝ) :
      Full (J.face k.one_frame P.seed.fourier hη hl σ θ v) k.sharp := (hf σ θ v).mono hB
  have hray (σ : Sign) (θ : Sphere) (v : ℝ) : rayRow I.transported σ θ v S ≤
      ENNReal.ofReal (k.sharp * z.η) := J.full_rays k.one_frame P.seed.fourier hη hl (hf' σ θ v)
  have J' : R.toPrefixLabels.FrameInputs P.seed.heat k.chart k.initial k.ordinary k.lapse
      D.d.η.toReal z.η (k.broad * z.η) :=
    I.frameInputs H hcap hord hlap.one (fun y hy => (hlap.gradient z.m_mem.1.le hy).trans
      (mul_le_mul_of_nonneg_left z.m_le (zero_le_one.trans hlap.one))) ⟨hbη₀,hbη⟩
      fun σ θ v => (hray σ θ v).trans (ENNReal.ofReal_le_ofReal hsb)
  have h₂ : I.runningRow 1 S ≤ ENNReal.ofReal (k.broad * z.η) := by
    refine iSup_le fun σ => iSup_le fun θ => iSup_le fun v => ?_
    have hC : 0 ≤ k.initial := zero_le_one.trans hcap.one_le
    refine (supremumRow_le (I.uniformDatum N.comparison) (C₀ := k.initial * D.d.η.toReal)
      (mul_nonneg (zero_le_one.trans hord.one) hη.le) (by positivity)
      (mul_nonneg hC hcap.nonneg) (hord.energies σ θ v) (hray σ θ v) (hb σ θ)
      fun x => ⟨(hcap.pointwise σ θ x).2.2.1,(hcap.pointwise σ θ x).1⟩).trans ?_
    exact ENNReal.ofReal_le_ofReal (second_row_cost hη.le hC (by positivity) I.input
      (hsb.trans hbη) hsum)
  refine ⟨fun i => ?_,⟨J',hframe J',J,hl,hf',
    fun Q => J.sharp_bounds k.one_frame P.seed.fourier hη hl hs₁ hf' Q,
    fun σ θ v => J.full_source k.one_frame P.seed.fourier hη hl (hf' σ θ v)⟩⟩
  fin_cases i
  · exact iSup_le fun σ => iSup_le fun θ => iSup_le fun v =>
      (hray σ θ v).trans (ENNReal.ofReal_le_ofReal hsb)
  · exact h₂
  · exact (runningRow_third_le _ _).trans h₂

end Curvature.Strategy.Provisional
