import Curvature.Initial.CapSupply.Side

/-!
# Trace and scalar bounds on one cap

Lemma 62.11, `st:initial-dd:near-supply:cap`. The two constants
are chosen before the input, frequency, center and amplitudes.
An L² class supported on the prescribed polar product determines
an input to the bounded-frequency operator, including the zero class.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapSupply
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport band cap width extended)
open Bounds (D Bounded)
open Inversion (Seed Amplitude)
open Differentiate (unit normalization)
open Optical.NormalData (plus)
open PacketInput (Parameters Input)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


theorem spectral {Λ B : ℝ} (hB : 2 ≤ B) (hΛ : 1 ≤ Λ) {E : Set Sphere}
    (f : FIO.Scalar) :
    (∀ᵐ ξ ∂volume, ¬ (‖ξ‖ ∈ Icc (Λ/B) (B*Λ) ∧ unit ξ ∈ E) → f ξ = 0) ↔
      ∃ g : D, g.val = f ∧ g ∈ band Λ B ∧ AngleSupport g E := by
  constructor
  · intro h
    have hm : f ∈ D := by
      refine ⟨B*Λ,mul_pos (by linarith) (by linarith),?_⟩
      exact h.mono fun _ he hl => he (fun hx => hl.not_ge hx.1.2)
    exact ⟨⟨f,hm⟩,rfl,h.mono (fun _ he hl => he (fun hx => hl hx.1)),
      h.mono (fun _ he hl => he (fun hx => hl hx.2))⟩
  rintro ⟨g,rfl,hg,hs⟩
  change ∀ᵐ ξ ∂volume, ‖ξ‖ ∉ Icc (Λ/B) (B*Λ) → g.val ξ = 0 at hg
  filter_upwards [hg,hs] with ξ h₁ h₂ hξ
  by_cases hh : ‖ξ‖ ∈ Icc (Λ/B) (B*Λ)
  · exact h₂ (fun hx => hξ ⟨hh,hx⟩)
  exact h₁ hh

/-- Borel data given on the cap itself admit the required extension. -/
theorem extend {B c Λ : ℝ} (hB : 2 ≤ B) (hc : 1 ≤ c) (hΛ : 1 ≤ Λ)
    (hh : c * (width hΛ).val ≤ 1/4) (ν : Sphere)
    (d : Space × cap ν (c * (width hΛ).val) → ℂ) (hd : Measurable d)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ z, ‖d z‖ ≤ C) :
    ∃ b : Amplitude, Bounded b ∧
      (∀ x (w : cap ν (c * (width hΛ).val)), b (x,w.val) = d (x,w)) ∧
      ∀ x w, w ∉ cap ν (c * (width hΛ).val) → b (x,w) = 0 := by
  let A : DiagonalCaps.Caps := ⟨Λ,B,c,{ν},hΛ,hB,hc,by
    change c * Λ^(-(1/2:ℝ)) ≤ 1/4 at hh
    rwa [Real.rpow_neg (by linarith : 0 ≤ Λ),← Real.sqrt_eq_rpow] at hh⟩
  let S : DiagonalCaps.Side A := ⟨ν,rfl,A.band,measurableSet_Icc,ordConnected_Icc,Subset.rfl⟩
  have he : cap ν (c * (width hΛ).val) = S.cap :=
    congrArg (fun r => cap ν (c*r)) (width_eq A)
  revert C d
  rw [he]
  exact fun b hb _ hC h => S.exists_extension b hb hC h

theorem supply (P : Parameters) {B c : ℝ} (hB : 2 ≤ B) (hc : 1 ≤ c) :
    ∃ C A : ℝ, 1 ≤ C ∧ 1 ≤ A ∧ ∀ {ε : ℝ} (I : Input P ε) {Λ : ℝ} (hΛ : 1 ≤ Λ),
      c * (width hΛ).val ≤ 1/4 → ∀ {ν : Sphere} {f : D}, f ∈ band Λ B →
      AngleSupport f (cap ν (c * (width hΛ).val)) →
      (∀ {d : Amplitude} (hd : Bounded d),
        I.phase.leafSup plus d (cap ν (c * (width hΛ).val)) < ⊤ →
        eLpNorm (I.phase.T plus hd f) 2 I.geometry.volumeG ≤
          ENNReal.ofReal (C * Λ * (width hΛ).val) *
          I.phase.leafSup plus d (cap ν (c * (width hΛ).val)) * ‖f.val‖ₑ) ∧
      (∀ {b₀ : Sphere → ℂ} {r : Amplitude} {V : ℝ} (H : Symbol b₀ r V),
        eLpNorm (I.phase.T plus H.bounded f) 2 I.geometry.volumeG ≤
          ENNReal.ofReal (A * V) * ‖f.val‖ₑ) := by
  refine ⟨coCost B c,scalarCost P B c,coCost_one B c,scalarCost_one P B c,?_⟩
  intro ε I Λ hΛ hh ν f hf hs
  exact ⟨fun hd hG => trace_bound I hc hΛ hh hf hs hd hG,
    fun H => scalar_bound I hB hc hΛ hh hf hs H⟩

end Curvature.Initial.CapSupply
