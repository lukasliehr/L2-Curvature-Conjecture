import Curvature.Strategy.PrefixWaves.CapClasses
import Curvature.Strategy.Provisional.Tails

/-!
# The wave conclusions on a selected prefix

Step 3 of `st:a28-optical-prefix:main`. The hypothesis on the cap traces in `depth:annular-wave`
holds for every annular wave when the cap size is at most `ε_sel`, by item (0) of
`st:active-inverse:selected:main` and `st:wave:cap-trace`. The square integrable majorant of
`b⁻¹|τ|` is the one of the prefix inputs. Hence face records give the fixed-face wave data, the
estimates on all closed cuts of positive length, the cap norms at every single time and the first
completed evolution of every annular wave, with no further condition.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.PrefixWaves

open Angular (Space)
open Angular.Frequency (Sign)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (prefixConstant)
open ProductSlab (CommonChart Window chartWeight η₀)
open Provisional
open Strichartz (Annular partialD radialPower spectralNorm wave)
open Strichartz.FixedFace (WaveData energyOne energyTwo initial jointPhase)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The graph weight `η_* = (40K_W·10⁴K_W²)⁻¹` is positive. -/
theorem graphWeight_pos {K : ℝ} (hK : 1 ≤ K) : 0 < η₀ K := by
  have := zero_lt_one.trans_le hK
  rw [η₀,ProductSlab.C₁]
  positivity

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {S d : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}

/-- The wave conclusions of `st:a28-optical-prefix:main` at the constant `K = K_W` and the weight
`η_* = (40K_W·10⁴K_W²)⁻¹`. The coefficient bound is `K_W m`, the scalar constant is `β`, and
`max(K_W m,β) ≤ η_*` is part of the fixed-face data. -/
structure WaveOutputs (I : Inputs P D hs S d z) (K : ℝ) : Prop where
  /-- The fixed-face wave data at the comparison `2e^{2d_*}`. -/
  data : WaveData I.labelled (prefixConstant d) K z.ε z.M (η₀ K)
  /-- The compact-test estimates and the two completed evolutions on every cut `[a,b] ⊆ [0,S]` with
  `a < b`, at `C = 100(10⁴K_W²)`. -/
  cuts : ∀ W : Window S, ∃ hc : CommonChart I.labelled W (prefixConstant d) K z.ε z.M
    (η₀ K), CutWaves hc
  /-- The cap spaces and their norms at every single time, by restriction from `[0,S]`. -/
  caps : ∀ t : Icc 0 S, CapNorms data.chart.leafMetrics (chartWeight (η₀ K)) t
  /-- The first completed evolution of every annular wave `S_σf`. -/
  annular : ∀ (σ : Sign) {f : Space → ℂ}, Annular f →
    AnnularEvolution data.chart (wave (jointPhase I.labelled σ) f)
  /-- The norms of the cap pair and the two initial energies at `C_in = (2π)^{3/2}C_sel`. -/
  initial : ∀ (σ : Sign) {f : Space → ℂ}, Annular f →
    TraceNorms (fun x => wave (jointPhase I.labelled σ) f (initial I.labelled.toFramed,x))
        (fun x => partialD (I.labelled.setting I.labelled.full)
          (wave (jointPhase I.labelled σ) f) 0 (initial I.labelled.toFramed,x)) ∧
      energyOne I.labelled.toFramed I.labelled.full (wave (jointPhase I.labelled σ) f)
          (initial I.labelled.toFramed) ≤
        forwardConstant P * spectralNorm (radialPower 1 f) ∧
      energyTwo I.labelled.toFramed I.labelled.full (wave (jointPhase I.labelled σ) f)
          (initial I.labelled.toFramed) ≤
        forwardConstant P * spectralNorm (radialPower 2 f)

/-- The wave conclusions for a selected datum with face records. The constant `K_W` is chosen after
the preparation P, the distortion bound `d₀` and the lapse constant `C_ℓ`. The conditions are
`max(η,β) ≤ η_*/K_W`, the cap size at most `ε_sel` and the uniform bounds of the prefix inputs. -/
theorem wave_outputs (P : Choices p) (d₀ : ℝ) {Cl : ℝ} (hC : 1 ≤ Cl) :
    ∃ (K : ℝ) (hK : 1 ≤ K), ∀ {q : Selected.Numbers} (hq : max q.η q.β ≤ η₀ K / K)
      (Y : Selected.Datum P q)
      (I : Inputs P Y.input Y.threshold Y.S q.d (q.sizes (eta_le_one hK hq))),
      I.toGeometry = Y.geometry → Y.input.d.η.toReal ≤ P.inverse.ε →
      ∀ {B : ℝ}, TailBounds I.transported B →
      ∀ {k : RecordConstants}, k.distortion = d₀ → k.lapse = Cl → FaceRecords k I →
        WaveOutputs I K := by
  obtain ⟨K,hK,h⟩ := annular_wave P d₀ hC
  refine ⟨K,hK,?_⟩
  intro q hq Y I hI he B hB k hk hl R
  obtain ⟨hW,h₁,h₂,h₃⟩ := h hq Y I hI hk hl R
  obtain ⟨G,-,-,hG,hb⟩ := hB.majorant
  exact ⟨hW,h₁,h₂,fun σ _ hf => h₃ hG (fun σ t ht x θ => hb σ θ t ht x) σ hf
    (wave_traces I he hW σ hf).1,fun σ _ hf => wave_traces I he hW σ hf⟩

end Curvature.Strategy.PrefixWaves
