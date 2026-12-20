import Curvature.Harmonic.Transition.Absorption
import Curvature.Harmonic.Transition.Identities
import Curvature.Harmonic.Transition.Inverse.Basic

/-!
# Localized ordered derivatives on the transition domain

For `st:fd019-2:atlas`, Step 3, multiplication by the cutoff preserves
the small H¹ norm. On its open plateau the differentiated products
give the original derivatives in their original order.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition
open Sobolev (directional directional_congr axis)
open FixedChart (MetricField Strong)
open RicciCoordinates (part)

variable {U V : Set X} {k : ℕ} {w w' : ℕ → Scalar} {φ : Scalar}

theorem Small.mono (h : Small U k w) (hs : V ⊆ U) : Small V k w :=
  fun l hl => (h l hl).mono_measure (Measure.restrict_mono_set _ hs)

theorem Small.congr (h : Small U k w) (ho : IsOpen U) (he : ∀ n, EqOn (w n) (w' n) U) :
    Small U k w' := by
  intro l hl
  refine strong_of_eqOn (h l hl) ho (fun n x hx => ?_) (eqOn_refl _ _)
  exact (directional_congr ((he n).eventuallyEq_of_mem (ho.mem_nhds hx)) _).eq_of_nhds

private theorem directional_last (l : List (Fin 3)) (i : Fin 3) (f : Scalar) :
    directional ((l ++ [i]).map axis) f = directional (l.map axis) (part i f) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.cons_append, List.map_cons,directional,ih]

theorem Small.derivative (h : Small U (k+1) w) (i : Fin 3) :
    Small U k (fun n => part i (w n)) := by
  intro l hl
  have ht := h (l ++ [i]) (by simpa using hl)
  simp_rw [directional_last] at ht
  exact ht

theorem Small.of_part (h₀ : Strong (volume.restrict U) 2 w 0)
    (h : ∀ i, Small U k (fun n => part i (w n))) : Small U (k+1) w := by
  intro l hl
  induction l using List.reverseRecOn with
  | nil => exact h₀
  | append_singleton l i _ =>
    simp_rw [directional_last]
    exact h i l (by simpa using hl)

private theorem strong_fixed (V : Set X) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Strong (volume.restrict V) ⊤ (fun _ => φ) φ := by
  have hm : MemLp φ ⊤ (volume.restrict V) := hφ.continuous.memLp_of_hasCompactSupport hk
  exact ⟨fun _ => hm,hm,by simp⟩

theorem Small.cutoff (h : Small V 1 w) (ho : IsOpen V)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) V) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Small V 1 (fun n => φ * w n) := by
  have hw₀ : Strong (volume.restrict V) 2 w 0 := h [] (by simp)
  have hc := strong_fixed V hφ hk
  intro l hl
  match l with
  | [] => simpa only [Pi.zero_apply,mul_zero] using! (hc.mul (r := 2) hw₀)
  | [i] =>
    have h₁ : Strong (volume.restrict V) 2 (fun n => part i (w n)) 0 := h [i] le_rfl
    have hc' : ContDiff ℝ ∞ (part i φ) :=
      (hφ.fderiv_right (by simp)).clm_apply contDiff_const
    have hi := strong_fixed V hc' (hk.fderiv_apply ℝ (axis i))
    have hj := (hc.mul (r := 2) h₁).add (hi.mul (r := 2) hw₀)
    simp only [Pi.zero_apply,mul_zero,add_zero] at hj
    refine strong_of_eqOn hj ho (fun n x hx => ?_) (eqOn_refl _ _)
    change φ x * part i (w n) x + part i φ x * w n x = part i (φ * w n) x
    rw [part, part, part, fderiv_mul' (hφ.differentiable (by simp) x)
      (((hw n).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))]
    rfl
  | _::_::_ => simp at hl

/-- Absorb a finite family of coupled terms on V, then remove the
cutoff on every open subset U of its plateau. -/
theorem cutoff_gain {ι : Type*} [Fintype ι] {A : ℕ → MetricField} {v : ι → ℕ → Scalar}
    (ho : IsOpen V) (ho' : IsOpen U) (hu : U ⊆ V)
    (hA : ∀ n, ContDiffOn ℝ ∞ (A n) V) (ha : ∀ n, ∀ x ∈ V, ‖A n x - 1‖ ≤ 1/2)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ V)
    (h₁ : EqOn φ (fun _ => 1) U)
    (hv : ∀ i n, ContDiffOn ℝ ∞ (v i n) V) (hl : ∀ i, Small V 1 (v i))
    (hp : ∀ i, ∃ (C : ℝ) (b : ℕ → ℝ), Tendsto b atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      (eLpNorm (principal (A n) (φ * v i n)) 2 (volume.restrict V)).toReal ≤
        b n + C * ∑ j, Absorption.cost V (φ * v j n)) :
    (∀ i, Small U 2 (v i)) ∧ ∀ i, TendstoUniformlyOn (v i) 0 atTop U := by
  obtain ⟨h₂,ht⟩ := absorption_eventually (u := fun i n => φ * v i n) ho hA ha
    (fun i n => hφ.contDiffOn.mul (hv i n)) (fun _ _ => hk.mul_right)
    (fun _ _ => tsupport_mul_subset_left.trans hs)
    (fun i => (hl i).cutoff ho (hv i) hφ hk) hp
  have he (i n) : EqOn (φ * v i n) (v i n) U := by
    intro x hx
    rw [Pi.mul_apply,h₁ hx,one_mul]
  exact ⟨fun i => ((h₂ i).mono hu).congr ho' (he i),
    fun i => ((ht i).mono hu).congr (.of_forall (he i))⟩

end Curvature.Harmonic.Transition
