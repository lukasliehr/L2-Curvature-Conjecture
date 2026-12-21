import Curvature.Sharp.Resolution.Support

/-!
# The scalar dyadic partition

The bounds hold for arbitrary finite truncations. Every fixed
frequency is recovered exactly once the truncation contains a
sufficiently long initial segment.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ENat ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

variable (C : Cutoff)

theorem p_sum_bounds (A : Finset ℕ) (ξ : X) :
    ∑ j ∈ A, p C j ξ ∈ Icc (0:ℝ) 1 := by
  let J := A.sup id
  have ha : A ⊆ Finset.range (J+1) :=
    fun _ hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  refine ⟨Finset.sum_nonneg fun j _ => (p_range C j ξ).1,?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg ha (fun j _ _ => (p_range C j ξ).1)).trans
    ((telescope C J ξ).trans_le (low_range C J ξ).2)

theorem p_sum_of_subset {J : ℕ} {A : Finset ℕ} (h : Finset.range (J+1) ⊆ A) (ξ : X) :
    low C J ξ ≤ ∑ j ∈ A, p C j ξ := by
  rw [← telescope]
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun j _ _ => (p_range C j ξ).1)

theorem p_sum_eventually (ξ : X) :
    ∀ᶠ A : Finset ℕ in atTop, ∑ j ∈ A, p C j ξ = 1 := by
  obtain ⟨J,hJ⟩ := (low_eventually C ξ).exists
  filter_upwards [eventually_ge_atTop (Finset.range (J+1))] with A hA
  exact (p_sum_bounds C A ξ).2.antisymm (hJ.symm.trans_le (p_sum_of_subset C hA ξ))

theorem p_hasSum (ξ : X) : HasSum (fun j => p C j ξ) 1 :=
  tendsto_const_nhds.congr' ((p_sum_eventually C ξ).mono fun _ he => he.symm)

theorem p_tsum (ξ : X) : ∑' j, p C j ξ = 1 := (p_hasSum C ξ).tsum_eq

theorem active (ξ : X) : ∃ A : Finset ℕ, A.card ≤ 2 ∧ ∀ j, j ∈ A ↔ p C j ξ ≠ 0 := by
  classical
  have h := p_overlap C ξ
  have hf := finite_of_encard_le_coe (k := 2) (by exact_mod_cast h :
    {j | p C j ξ ≠ 0}.encard ≤ ((2:ℕ) : ℕ∞))
  refine ⟨hf.toFinset,?_,fun j => hf.mem_toFinset⟩
  rw [hf.encard_eq_coe_toFinset_card] at h
  exact_mod_cast h

theorem p_sq_bounds (ξ : X) :
    ∑' j, p C j ξ ^ 2 ∈ Icc (1/2:ℝ) 1 := by
  obtain ⟨A,hA,hp⟩ := active C ξ
  have hz (j : ℕ) (hj : j ∉ A) : p C j ξ = 0 := by_contra fun h => hj ((hp j).mpr h)
  have he := p_tsum C ξ
  rw [tsum_eq_sum hz] at he
  rw [tsum_eq_sum (s := A) (fun j hj => by rw [hz j hj]; norm_num)]
  constructor
  · have hh := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun j => p C j ξ)
    simp only [one_mul,he,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    have hu := mul_le_mul_of_nonneg_right (show (A.card:ℝ) ≤ 2 by exact_mod_cast hA)
      (show 0 ≤ ∑ j ∈ A, p C j ξ ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  · refine (Finset.sum_le_sum (s := A) fun j _ => ?_).trans_eq he
    rw [sq]
    exact mul_le_of_le_one_left (p_range C j ξ).1 (p_range C j ξ).2

end Curvature.Sharp
