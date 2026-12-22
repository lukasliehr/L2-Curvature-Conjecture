import Curvature.Exterior.Phase.Chart.Inputs

/-!
# Phase and normalized fields at terminal position

Step 3 of Proposition 70.35 (`st:a16-exterior:phase`). At order m
the coefficient bounds at orders two and m+1 suffice. The order-four
wave and the first-order difference of normals are obtained from
the same estimate at order five, using only coefficients through
order six. The low threshold is unchanged in both applications.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real
noncomputable section

namespace Curvature.Exterior.Phase.Chart

open Momentum (domain defect)
open Normalized (b N NStar Ω)
open RoundJets (W Index)
open Optical.JetProducts (jet nonneg mono)

variable {Λ D₂ D D₆ : ℝ}

theorem estimate (m : ℕ) (hΛ : 1 ≤ Λ) (h₂ : 1 ≤ D₂) (hD : 1 ≤ D) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ {R R₀ S ε : ℝ} (d : ScaledPhase Λ R R₀ S),
      R₀ < R/2 → √Λ/R < 1/16 → ε ∈ Icc (0:ℝ) 1 →
      low hΛ h₂ * (1+4*low hΛ h₂) * ε ≤ 1/8 →
      Coefficients d 2 D₂ ε → Coefficients d (m+1) D ε → Bounds d m P ε := by
  obtain ⟨A,hA,ha⟩ := inputs m hΛ h₂ hD
  obtain ⟨T,_,ht⟩ := PhaseValue.estimate m hA
  obtain ⟨U,_,hu⟩ := Normalized.estimate m hΛ hA
  let P := max A (max T U)
  have h₁ : A ≤ P := le_max_left ..
  have h₂' : T ≤ P := (le_max_left ..).trans (le_max_right ..)
  have h₃ : U ≤ P := (le_max_right ..).trans (le_max_right ..)
  refine ⟨P,hA.trans h₁,?_⟩
  intro R R₀ S ε d hR hs he hl hc hc'
  have H := ha d hR hs he hl hc hc'
  have hn (c : Index) (s : ℝ) (h : s ∈ d.J) (w : W) (hw : w ∈ domain) :=
    hu d c he H.metric (fun t h' u hy hz => H.momentum c t h' u ⟨hy,hz⟩) s h w hw.1 hw.2
  have hb := mul_le_mul_of_nonneg_right h₃ he.1
  refine ⟨fun c s h w hw => (H.momentum c s h w hw).1,
    fun c s h w hw => (H.momentum c s h w hw).2.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ he.1) d.scale_pos.le),
    fun c s h w hw => ?_,fun c s h w hw => ?_,fun c s h w hw => ?_,
    fun c s h w hw => ?_,fun c s h w hw => ?_⟩
  · exact (ht d c hR ε he H.symbol (H.momentum c) _ (d.scaled_time h) w hw).trans
      (mul_le_mul_of_nonneg_right h₂' he.1)
  · exact (le_add_of_nonneg_right nonneg).trans ((hn c s h w hw).1.trans hb)
  · exact (le_add_of_nonneg_left nonneg).trans ((hn c s h w hw).1.trans hb)
  · exact (hn c s h w hw).2.1.trans (div_le_div_of_nonneg_right hb d.scale_pos.le)
  exact (hn c s h w hw).2.2.trans h₃

theorem extra (hΛ : 1 ≤ Λ) (h₂ : 1 ≤ D₂) (h₆ : 1 ≤ D₆) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ {R R₀ S ε : ℝ} (d : ScaledPhase Λ R R₀ S),
      WaveFormula.Maximal d → R₀ < R/2 → √Λ/R < 1/16 → ε ∈ Icc (0:ℝ) 1 →
      low hΛ h₂ * (1+4*low hΛ h₂) * ε ≤ 1/8 →
      Coefficients d 2 D₂ ε → Coefficients d 6 D₆ ε → Extras d P ε := by
  obtain ⟨A,hA,ha⟩ := estimate 5 hΛ h₂ h₆
  have hL : 1 ≤ max D₆ A := h₆.trans (le_max_left ..)
  obtain ⟨U,_,hu⟩ := WaveJets.estimate 4 Λ hL
  refine ⟨max A U,hA.trans (le_max_left ..),?_⟩
  intro R R₀ S ε d hm hR hs he hl hc hc'
  have H := ha d hR hs he hl hc hc'
  have h₄ := hc'.lower (by decide : 4 ≤ 6)
  have h₅ := hc'.lower (by decide : 5 ≤ 6)
  have hD := mul_le_mul_of_nonneg_right (le_max_left D₆ A) he.1
  have hP := mul_le_mul_of_nonneg_right (le_max_right D₆ A) he.1
  constructor
  · intro c s h w hw
    refine le_trans (hu d c hm he ?_ ?_ s h w hw.1 hw.2)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) he.1)
        d.scale_pos.le)
    · intro r hr Y hY
      have hy := ScaledPhase.B_subset_D hY
      exact ⟨(h₅.metric hr hy).trans hD,(h₄ _ hr _ hy).2.trans
        (div_le_div_of_nonneg_right hD d.scale_pos.le)⟩
    intro r hr u hy hz
    have h₁ := H.regular c r hr u ⟨hy,hz⟩
    exact ⟨(H.normal c r hr u ⟨hy,hz⟩).trans hP,
      (add_le_add (mono (by decide : 4 ≤ 5)) (mono (by decide : 4 ≤ 5))).trans
        (h₁.trans (le_max_right ..))⟩
  intro c s h w hw
  exact (mono (by decide : 1 ≤ 5)).trans ((H.contrast c s h w hw).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) he.1)
      d.scale_pos.le))

end Curvature.Exterior.Phase.Chart
