import Curvature.Initial.PhysicalVelocity.Compact

/-!
# Uniform rectangular bounds for all three multipliers

For `st:physical-metric:word-transfer:estimate`, the differentiated
oscillation can equivalently be estimated using the original
scalar kernel at input λh, with the extra column component placed
in its multiplier. The spatial derivative multiplier is divided
by the common weight, with value zero where the weight vanishes.
-/

open Filter MeasureTheory Set
open scoped Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PhysicalVelocity
open Angular (Sphere Space)
open CapArea (Frame chart)
open Inversion (Seed Sign Amplitude p)
open Differentiate (leading partialX)
open Parabolic.Graph (Field)

def Control (B : ℝ) (a : Amplitude) :=
  ∀ (x : Space) {ν : Sphere} (b : Frame ν), Jet B (fun y => a (x,chart b y))

def divided (g h : Field) (u : Seed) (σ : Sign) (i : I) : Amplitude :=
  fun z => partialX i (correction g h u σ) z / (weight g h z.1 : ℂ)

structure Multipliers (g h : Field) (u : Seed) (σ : Sign) (C : ℝ) : Prop where
  value : Control (C * d g h) (correction g h u σ)
  main : ∀ i, Control (C * d g h) (leading (p u σ) (correction g h u σ) i)
  lower : ∀ i, Control C (divided g h u σ i)

variable {g h : Field} {u : Seed} {σ : Sign} {A : ℝ} (D : Input g h u)

include D in
theorem Input.divided_measurable (σ : Sign) (i : I) : Measurable (divided g h u σ i) :=
  (Differentiate.partial_smooth (D.correction_smooth σ) i).continuous.measurable.div
    (Complex.measurable_ofReal.comp (D.weight_measurable.comp measurable_fst))

include D in
theorem Input.cancel (σ : Sign) (i : I) (z : Space × Sphere) :
    (weight g h z.1 : ℂ) * divided g h u σ i z = partialX i (correction g h u σ) z := by
  obtain ⟨x,w⟩ := z
  change (weight g h x : ℂ) * (partialX i (correction g h u σ) (x,w) / (weight g h x : ℂ)) = _
  by_cases hz : weight g h x = 0
  · rw [D.partial_eq,hz,Complex.ofReal_zero,zero_mul,zero_mul]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz)

theorem uniform_multipliers (ha : 0 ≤ A) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {g h : Field} {u : Seed} {σ : Sign}, Input g h u → Outer A u σ → Multipliers g h u σ C := by
  obtain ⟨C,hC,hc⟩ := uniform_profile ha
  have hp := zero_le_one.trans hC
  refine ⟨C,hC,?_⟩
  intro g h u σ D H
  have hd := d_nonneg g h
  have hc' {x : Space} (hx : 3/4 ≤ ‖x‖) {ν : Sphere} (b : Frame ν) (k : Index) :
      Jet (C*d g h) (fun y =>
        d g h • profile k (parameters g h u σ x 0 (chart b y))) := by
    exact ((hc D H hx b 0 k).scale (d g h)).mono
      (by rw [Real.norm_of_nonneg hd,mul_comm])
  constructor
  · intro x ν b
    by_cases hx : 3/4 ≤ ‖x‖
    · convert! hc' hx b (some none) using 1
      funext y
      rw [correction,D.speed_eq,Complex.ofReal_mul,Complex.real_smul]
      rfl
    simp only [D.inner_zero σ (not_le.mp hx)]
    exact jet_const (by rw [norm_zero]; positivity)
  · intro i x ν b
    by_cases hx : 3/4 ≤ ‖x‖
    · convert! hc' hx b (some (some i)) using 1
      funext y
      have he : partialX i (p u σ) (x,chart b y) = Inversion.q u σ (x,chart b y) i :=
        (Inversion.q_entry u σ (x,chart b y) i).symm
      rw [leading,correction,D.speed_eq,Complex.ofReal_mul,he,Complex.real_smul,mul_assoc]
      rfl
    simp only [leading,D.inner_zero σ (not_le.mp hx),zero_mul]
    exact jet_const (by rw [norm_zero]; positivity)
  intro i x ν b
  by_cases hx : 3/4 ≤ ‖x‖
  · by_cases hw : weight g h x = 0
    · simp only [divided,hw,Complex.ofReal_zero,div_zero]
      exact jet_const (by rw [norm_zero]; exact hp)
    convert! hc D H hx b i none using 1
    funext y
    rw [divided,D.partial_eq,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hw)]
    rfl
  simp only [divided,D.inner_partial_zero σ (not_le.mp hx),zero_div]
  exact jet_const (by rw [norm_zero]; exact hp)

end Curvature.Initial.PhysicalVelocity
