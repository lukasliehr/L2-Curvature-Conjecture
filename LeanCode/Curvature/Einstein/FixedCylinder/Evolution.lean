import Curvature.Einstein.FixedCylinder.Region
import Curvature.Einstein.Filled.Estimates

/-!
# Evolution after spatial cutoff

For `st:a16-harmonic-overlap:model` the existence time is chosen at
the order-two cap before the amplitude, the higher bounds and the data.
The same solution has all mixed bounds, each linear in the amplitude.
The constraint equations are used only inside the smaller initial ball.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Einstein.FixedCylinder

open Extension.Ball.Density (D₁)
open Weighted (MemSobolev)
open CanonicalSlab (initial initialMetric initialVelocity inputSize inputSize_nonneg)
open CanonicalData (g₀ g₁)
open Iteration (Domain size pathSize openSlab metricField timeJet Uniform)
open Reduction (State E)

variable {Λ a T B₂ : ℝ} {D B : ℕ → ℝ} {h k : ConstraintFields.Field}

structure Localized (Λ a : ℝ) (B : ℕ → ℝ) (h k : ConstraintFields.Field) : Prop where
  patch : ConstraintFields.Patch univ h k
  bounds : ∀ x, Weighted.TensorChange.Comparable (h x) Λ⁻¹ Λ
  decay : CanonicalSlab.Decay h
  vacuum : ConstraintFields.Vacuum (ball (0:Domain) (7/4)) h k
  gradient : ∀ m : ℕ, MemSobolev ⊤ m (D₁ h)
  second : ∀ m : ℕ, MemSobolev ⊤ m k
  bound : ∀ m : ℕ, inputSize m h k ≤ B m * a

theorem Localized.estimate (d : Localized Λ a B h k) (hd : Filled.Costs Λ D)
    (ha : a ≤ 1) (he : B 2 = B₂) (hb : 0 ≤ B₂) {r : ℕ} (hr : 2 ≤ r) :
    MemSobolev ⊤ r (initial h k) ∧
    size r (initial h k) ≤ D r * (1+B₂)^r * B r * a := by
  obtain ⟨hm,hs⟩ := hd.2 r hr _ _ d.patch d.bounds (d.gradient r) (d.second r)
  have hl := d.bound 2
  rw [he] at hl
  have hc := hl.trans (mul_le_of_le_one_right hb ha)
  have hp := inputSize_nonneg 2 h k
  refine ⟨hm,hs.trans ?_⟩
  rw [mul_assoc (D r * _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add_right hc _) _) (hd.1 _).le) (d.bound r) (inputSize_nonneg _ _ _)
      (mul_nonneg (hd.1 _).le (by positivity))

theorem evolution (hΛ : 1 ≤ Λ) (hb : 0 ≤ B₂) :
    ∃ (T R : ℝ) (D : ℕ → ℝ) (C : ℕ → ℕ → ℝ),
      0 < T ∧ T ≤ 1 ∧ 1 ≤ R ∧ Filled.Costs Λ D ∧ (∀ j m, 0 < C j m) ∧
      ∀ (a : ℝ), a ∈ Icc (0:ℝ) 1 → ∀ (B : ℕ → ℝ), B 2 = B₂ →
      ∀ (h k : ConstraintFields.Field), Localized Λ a B h k →
        ∃ (G : Iteration.Field E) (U : Iteration.Field State),
          Uniform Λ T R C (initialMetric h) (initialVelocity h k) G U ∧
          HasData (openSlab T) (metricField G) (g₀ h) (g₁ h k) ∧
          (∀ x ∈ region T (Filled.cW hΛ), Chart.ricci (metric (metricField G)) x = 0 ∧
            ∀ i, scalarWave (metricField G) (coordinate i) x = 0) ∧
          ∀ j m : ℕ, let τ := duration T (Filled.cW hΛ)
            pathSize (Icc (-τ) τ) m (timeJet τ j U) ≤ Filled.rates D C B₂ B j m * a := by
  obtain ⟨D,hd⟩ := Filled.costs hΛ
  let I₂ := D 2 * (1+B₂)^2 * B₂
  have hi : 0 ≤ I₂ := mul_nonneg (mul_nonneg (hd.1 _).le (sq_nonneg _)) hb
  obtain ⟨T,R,C,ht,ht',hr,hc,H⟩ := CanonicalSlab.canonical_slab hΛ hi
  refine ⟨T,R,D,C,ht,ht',hr,hd,hc,fun a ha B he h k d => ?_⟩
  have est := fun r (h : 2 ≤ r) => d.estimate hd ha.2 he hb h
  have h₂ := (est 2 le_rfl).2
  rw [he] at h₂
  obtain ⟨G,U,s,hi',hv⟩ := H h k d.patch d.bounds d.decay
    (fun m => ((est (max 2 m) (le_max_left _ _)).1).lower_order (le_max_right _ _))
    (h₂.trans (mul_le_of_le_one_right hi ha.2))
  refine ⟨G,U,s,hi',fun x hx =>
    hv _ isOpen_ball d.vacuum x (strict T (Filled.cW_pos hΛ) hx),fun j m => ?_⟩
  have hh := s.high _ (duration_mem ht (Filled.cW_pos hΛ)) j m
  exact hh.trans ((mul_le_mul_of_nonneg_left (est _ (le_max_left 2 (m+j))).2
    (hc j m).le).trans_eq (mul_assoc _ _ _).symm)

end Curvature.Einstein.FixedCylinder
