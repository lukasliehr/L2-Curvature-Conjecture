import Curvature.Optical.Alignment.Dispersive.Slab
import Curvature.Optical.Alignment.Dispersive.Slice

/-!
# The null lapse and the pointwise dispersive conditions

Lemma `st:fd115-3:dispersive`. One constant C, depending on the profiles, `K` and `Λ`, bounds the
null lapse and its angular derivative by `Cη`. For `η ≤ (4800C)⁻²` the normalized phases `v_σ`
satisfy (D1)-(D5) with `ε = 1/800` and are `δ`-aligned with `δ = 1/2400`. For `S > 0` these are the
conditions of the phase family on the closed product. For `S = 0` they are read on the single slice.
-/

open Module Set
open scoped ContDiff Manifold RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere)
open Dispersive (Aligned angularD)
open Optical.NormalData (Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {K Λ : ℝ}

/-- The numbers of the smallness condition `η ≤ (4800C)⁻²`. -/
theorem alignment_smallness {C η : ℝ} (hC : 1 ≤ C) (hη : η ∈ Icc (0:ℝ) 1)
    (h : η ≤ ((4800*C)^2)⁻¹) : C * (√η+η) ≤ 1/2400 ∧ C * η ≤ 1/800 := by
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have h₁ : √η ≤ (4800*C)⁻¹ := by
    refine (Real.sqrt_le_sqrt h).trans_eq ?_
    rw [Real.sqrt_inv,Real.sqrt_sq (by positivity)]
  have h₂ : C * √η ≤ 1/4800 := by
    refine (mul_le_mul_of_nonneg_left h₁ hC₀.le).trans_eq ?_
    field_simp
  have h₃ : η ≤ √η := by
    have h₄ := Real.sqrt_le_one.mpr hη.2
    have h₅ := Real.sqrt_nonneg η
    calc η = √η * √η := (Real.mul_self_sqrt hη.1).symm
      _ ≤ √η * 1 := mul_le_mul_of_nonneg_left h₄ h₅
      _ = √η := mul_one _
  have h₄ := mul_le_mul_of_nonneg_left h₃ hC₀.le
  constructor <;> linarith [mul_add C (√η) η]

/-- **Lemma** `st:fd115-3:dispersive`. The constant only depends on the profiles, `K` and `Λ`. -/
theorem dispersive_conditions (p : Heat.Profiles) (K Λ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    (∀ {S η : ℝ} (D : SlabData p K Λ S η) (σ : Sign),
      (∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere),
        |D.T.b σ (t,x) θ - 1| + ‖angularD (D.T.b σ (t,x)) θ‖ ≤ C * η) ∧
      (η ≤ ((4800*C)^2)⁻¹ → (D.family σ).Hypotheses (Icc 0 S) (1/800) ∧
        Aligned (D.family σ) (Icc 0 S) (1/2400))) ∧
    ∀ {η : ℝ} (D : CapData K Λ η) (σ : Sign),
      (∀ (x : Space) (θ : Sphere),
        |D.b σ θ x - 1| + ‖angularD (fun ν => D.b σ ν x) θ‖ ≤ C * η) ∧
      (η ≤ ((4800*C)^2)⁻¹ → D.DispersiveSlice σ (1/800) ∧ D.AlignedSlice σ (1/2400)) := by
  obtain ⟨C₀,hC₀,h₁,h₂⟩ := pointwise_isometries p K Λ
  let C := max C₀ (lapseCost K)
  have hC : 1 ≤ C := hC₀.trans (le_max_left _ _)
  have hi {η : ℝ} (hη : 0 ≤ η) : C₀ * (√η+η) ≤ C * (√η+η) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (Real.sqrt_nonneg _) hη)
  have hl {η : ℝ} (hη : 0 ≤ η) : lapseCost K * η ≤ C * η :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hη
  refine ⟨C,hC,?_,?_⟩
  · intro S η D σ
    have hb : ∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere),
        |D.T.b σ (t,x) θ - 1| + ‖angularD (D.T.b σ (t,x)) θ‖ ≤ C * η := fun t ht x θ =>
      (D.lapse_sum σ θ (q := (t,x)) ht).trans (hl D.range.1)
    refine ⟨hb,fun hη => ?_⟩
    obtain ⟨h₃,h₄⟩ := alignment_smallness hC D.range hη
    refine D.family_conditions σ D.labels (δ := 1/2400) ordConnected_Icc subset_rfl (by norm_num)
      (by norm_num) (by norm_num) (fun t ht x θ => (hb t ht x θ).trans h₄) fun t ht x => ?_
    obtain ⟨Q,hQ,he⟩ := h₁ D σ t ht x
    exact ⟨Q,hQ,fun θ => (he θ).trans ((hi D.range.1).trans h₃)⟩
  · intro η D σ
    have hb (x : Space) (θ : Sphere) :
        |D.b σ θ x - 1| + ‖angularD (fun ν => D.b σ ν x) θ‖ ≤ C * η :=
      (D.lapse_sum σ θ x).trans (hl D.range.1)
    refine ⟨hb,fun hη => ?_⟩
    obtain ⟨h₃,h₄⟩ := alignment_smallness hC D.range hη
    refine D.slice_conditions σ (δ := 1/2400) (by norm_num) (by norm_num) (by norm_num)
      (fun x θ => (hb x θ).trans h₄) fun x => ?_
    obtain ⟨Q,hQ,he⟩ := h₂ D σ x
    exact ⟨Q,hQ,fun θ => (he θ).trans ((hi D.range.1).trans h₃)⟩

end Curvature.Optical.Alignment
