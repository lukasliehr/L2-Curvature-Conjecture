import Curvature.Exterior.GraphJets.Bounds.Actual

/-!
# Coefficient estimates on buffered maximal graphs

Lemma 70.11 (`st:fd094-1:graph-jets`). The order-m bound uses only
the graph jet through m and the model bounds through m+1. The next
graph derivative appears linearly. At order one use the sharper
estimate for the coefficient derivative, with the full ordered
Hessian measured pointwise.
-/

open Metric Set
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphJets

open Einstein (SpatialVector Mat)
open Optical.JetProducts (jet jet_le term mono)
open Extension.Ball.Density (D₂)
open Interior (O)
open Bounds (stateCost)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072

theorem coefficient_bounds {m : ℕ} (hm : 1 ≤ m) {K L τ : ℝ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hτ : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {p : Parameters} {η M H t : ℝ} {f : Fields} {j : ℕ}
      {c z : SpatialVector} {C : ℕ → ℝ} {d : Comparison p η f j c τ M C}
      {Y : ℝ × SpatialVector → SpatialVector},
      Buffered d H Y → t ∈ Icc 0 (width f j) → z ∈ O (3/8) →
      (∀ i ≤ m+1, C i ≤ L) → jet m (u d Y t) z ≤ K →
      jet m (A d Y t) z ≤ D * (1 + ‖iteratedFDeriv ℝ (m+1) (u d Y t) z‖) ∧
      jet m (forcing d Y t) z ≤ D * f.amplitude j * (1 + ‖iteratedFDeriv ℝ (m+1) (u d Y t) z‖) := by
  obtain ⟨B,hB,hb⟩ := Model.composed m hK hL hτ
  obtain ⟨W,hW,hw⟩ := Bounds.uniform m
  have hR : 1 ≤ stateCost K B := hB.trans (Bounds.stateCost_ge K B)
  refine ⟨_,Bounds.cost_pos m hR hB hW,?_⟩
  intro p η M H t f j c z C d Y h ht hz hC hu
  obtain ⟨hG,hQ⟩ := hb h ht hz hC hu
  obtain ⟨hl,hh⟩ := Bounds.state_jets h ht hz hm hK hB hG hu
  exact Bounds.actual h ht hz hm hR hB hW (norm_nonneg _) hw hl hh hQ

theorem coefficient_first {L τ : ℝ} (hL : 1 ≤ L) (hτ : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {p : Parameters} {η M H t : ℝ} {f : Fields} {j : ℕ}
      {c z : SpatialVector} {C : ℕ → ℝ} {d : Comparison p η f j c τ M C}
      {Y : ℝ × SpatialVector → SpatialVector},
      Buffered d H Y → t ∈ Icc 0 (width f j) → z ∈ O (3/8) → (∀ i ≤ 2, C i ≤ L) →
      ‖(fderiv ℝ (A d Y t) z : Chart.Lin SpatialVector (Mat 3))‖ ≤
        D * (f.amplitude j + ‖D₂ (u d Y t) z‖) ∧
      ‖fderiv ℝ (forcing d Y t) z‖ ≤ D * f.amplitude j * (1 + ‖D₂ (u d Y t) z‖) := by
  have hK : 1 ≤ τ + 2 := by linarith
  obtain ⟨B,hB,hb⟩ := Model.composed 1 hK hL hτ
  obtain ⟨W,hW,hw⟩ := Bounds.uniform 1
  let R := stateCost (τ+2) B
  have hBR : B ≤ R := Bounds.stateCost_ge _ _
  have hR := hB.trans hBR
  let D := max (W*B) (Bounds.cost 1 R B W)
  refine ⟨D,(Bounds.cost_pos 1 hR hB hW).trans_le (le_max_right _ _),?_⟩
  intro p η M H t f j c z C d Y h ht hz hC
  have hu := Bounds.u_first h ht hz
  obtain ⟨hG,hQ⟩ := hb h ht hz hC hu
  have ha := d.input.amplitude_nonneg j
  let T := ‖D₂ (u d Y t) z‖
  have hT : 0 ≤ T := norm_nonneg _
  have hl := (Bounds.state_jets h ht hz le_rfl hK hB hG hu).1
  have hh : jet 1 (state d Y t) z ≤ R * (1+T) := by
    refine jet_le fun k hk => ?_
    interval_cases k
    · exact ((term (le_refl 0)).trans hl).trans (le_mul_of_one_le_right
        (zero_le_one.trans hR) (le_add_of_nonneg_right hT))
    exact (Bounds.state_deriv h ht hz hB hG).trans
      (mul_le_mul hBR (add_le_add h.amplitude le_rfl) (add_nonneg ha hT) (zero_le_one.trans hR))
  have hf := (Bounds.actual h ht hz le_rfl hR hB hW hT hw hl hh hQ).2
  have hf' := (term (le_refl 1)).trans hf
  rw [norm_iteratedFDeriv_one] at hf'
  exact ⟨(Bounds.first_actual h ht hz hw hB hG).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg ha hT)),
    hf'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) ha) (by positivity))⟩

theorem forcing_value {L τ : ℝ} (hL : 1 ≤ L) (hτ : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {p : Parameters} {η M H t : ℝ} {f : Fields} {j : ℕ}
      {c z : SpatialVector} {C : ℕ → ℝ} {d : Comparison p η f j c τ M C}
      {Y : ℝ × SpatialVector → SpatialVector},
      Buffered d H Y → t ∈ Icc 0 (width f j) → z ∈ O (3/8) → (∀ i ≤ 1, C i ≤ L) →
      |forcing d Y t z| ≤ D * f.amplitude j := by
  obtain ⟨B,hB,hb⟩ := Model.composed 0 (by linarith : 1 ≤ τ + 2) hL hτ
  obtain ⟨W,hW,hw⟩ := Bounds.uniform 0
  refine ⟨W*B,mul_pos hW (zero_lt_one.trans_le hB),?_⟩
  intro p η M H t f j c z C d Y h ht hz hC
  have hu := (mono (Nat.zero_le 1)).trans (Bounds.u_first h ht hz)
  exact Bounds.zero_actual h ht hz hw hW (hb h ht hz hC hu).2

end Curvature.Exterior.GraphJets
